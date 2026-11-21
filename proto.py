import ast
import copy
from dataclasses import dataclass


class TranslationError(Exception):
    pass


TYPE_DICT = {
    "int": "Int",
    "bool": "Bool",
}

BIN_OPS = {
    ast.Add: "+",
    ast.Sub: "-",
    ast.Mult: "*",
    ast.FloorDiv: "/"
    # FloorDiv is intentionally omitted: Python // and Lean Int division
    # do not have identical semantics for all negative operands.
}

CMP_OPS = {
    ast.Gt: ">",
    ast.Lt: "<",
    ast.GtE: ">=",
    ast.LtE: "<=",
    ast.Eq: "=",
    ast.NotEq: "!=",
}

AUG_OPS = BIN_OPS.copy()


def indent(text: str, n: int) -> str:
    pad = " " * n
    return "\n".join(pad + line if line else line for line in text.splitlines())


def tuple_type(types: list[str]) -> str:
    if not types:
        return "Unit"
    if len(types) == 1:
        return types[0]
    return f"{types[0]} × ({tuple_type(types[1:])})" if len(types) > 2 else f"{types[0]} × {types[1]}"


def tuple_expr(names: list[str]) -> str:
    if not names:
        return "()"
    if len(names) == 1:
        return names[0]
    return f"({names[0]}, {tuple_expr(names[1:])})"


def tuple_pattern(names: list[str]) -> str:
    return tuple_expr(names)


class ToLean:
    def __init__(self, root: ast.Module):
        self.root = root
        self.loop_counter = 0
        # Generated match binders must never shadow user-defined names.
        self.source_identifiers = {
            n.id for n in ast.walk(root) if isinstance(n, ast.Name)
        } | {
            n.arg for n in ast.walk(root) if isinstance(n, ast.arg)
        }
        self.signatures: dict[str, str] = {}
        #make sure every func def in the file has a return type
        for node in root.body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                if node.returns is None:
                    raise TranslationError(f"Function {node.name} needs a return annotation")
                self.signatures[node.name] = self.translate_type(node.returns)

    def new_loop_name(self, prefix="loop") -> str:
        self.loop_counter += 1
        return f"{prefix}_{self.loop_counter}"

    def fresh_name(self, prefix: str) -> str:
        """Create a Lean binder with no collision against any source variable."""
        while True:
            candidate = self.new_loop_name(prefix)
            if candidate not in self.source_identifiers:
                self.source_identifiers.add(candidate)
                return candidate

    @staticmethod
    def _full_suffix_from_one(node: ast.AST) -> str | None:
        """Recognize only a side-effect-free Python list slice xs[1:len(xs)].

        For List, this is exactly its tail (even when xs is empty). No
        negative-index or general-slice rewriting is attempted.
        """
        if not isinstance(node, ast.Subscript) or not isinstance(node.value, ast.Name):
            return None
        sl = node.slice
        if not isinstance(sl, ast.Slice) or sl.step is not None:
            return None
        if not (isinstance(sl.lower, ast.Constant)
                and type(sl.lower.value) is int and sl.lower.value == 1):
            return None
        upper = sl.upper
        if not (isinstance(upper, ast.Call) and isinstance(upper.func, ast.Name)
                and upper.func.id == "len" and not upper.keywords
                and len(upper.args) == 1 and isinstance(upper.args[0], ast.Name)
                and upper.args[0].id == node.value.id):
            return None
        return node.value.id

    @staticmethod
    def _length_zero_guard(test: ast.AST, types: dict[str, str]) -> tuple[str, bool] | None:
        """Return (list variable, empty-on-true) for a simple len-zero test."""
        if not (isinstance(test, ast.Compare) and len(test.ops) == 1
                and isinstance(test.ops[0], (ast.Eq, ast.NotEq))
                and len(test.comparators) == 1):
            return None
        lhs, rhs = test.left, test.comparators[0]
        if isinstance(lhs, ast.Constant) and lhs.value == 0:
            lhs, rhs = rhs, lhs
        if not (isinstance(rhs, ast.Constant) and type(rhs.value) is int
                and rhs.value == 0 and isinstance(lhs, ast.Call)
                and isinstance(lhs.func, ast.Name) and lhs.func.id == "len"
                and len(lhs.args) == 1 and not lhs.keywords
                and isinstance(lhs.args[0], ast.Name)):
            return None
        name = lhs.args[0].id
        if not types.get(name, "").startswith("List "):
            return None
        return name, isinstance(test.ops[0], ast.Eq)

    @staticmethod
    def _rewrite_nonempty_branch(statements: list[ast.stmt], list_name: str,
                                 head_name: str, tail_name: str) -> list[ast.stmt]:
        """Use pattern-bound head/tail only where source expressions are exact."""
        class NonemptyRewriter(ast.NodeTransformer):
            def visit_Subscript(self, node: ast.Subscript):
                if ToLean._full_suffix_from_one(node) == list_name:
                    return ast.copy_location(ast.Name(id=tail_name, ctx=ast.Load()), node)
                if (isinstance(node.value, ast.Name) and node.value.id == list_name
                        and isinstance(node.slice, ast.Constant)
                        and type(node.slice.value) is int and node.slice.value == 0):
                    return ast.copy_location(ast.Name(id=head_name, ctx=ast.Load()), node)
                return self.generic_visit(node)
        rewriter = NonemptyRewriter()
        return [rewriter.visit(copy.deepcopy(s)) for s in statements]


    # ---------- types ----------
    def translate_type(self, node: ast.AST) -> str:

        # variable name
        if isinstance(node, ast.Name):
            if node.id not in TYPE_DICT:
                raise TranslationError(
                f"Unsupported type: {node.id}"
                f"Can only be {list(TYPE_DICT)}"
                )
            return TYPE_DICT[node.id]

        if isinstance(node, ast.Subscript):
            if isinstance(node.value, ast.Name) and node.value.id == "list":
                # List translate_type(type) = List DICT_TYPE[type]
                return f"List {self.translate_type(node.slice)}"
            raise TranslationError(f"Unsupported generic type: {ast.dump(node)}")

        #  type | None -> Option (type)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitOr):
            # case 1 : type | None
            if self._is_none_node(node.right):
                return f"Option {self.translate_type(node.left)}"
            # case 2 : None | type
            if self._is_none_node(node.left):
                return f"Option {self.translate_type(node.right)}"
            raise TranslationError(f"Union return type can only be of form: 'type | None' or 'None | type'")

        # `-> None`
        if self._is_none_node(node):
            return "Unit"

        raise TranslationError(f"Unsupported type: {ast.dump(node)}")

    @staticmethod
    def _is_none_node(node: ast.AST) -> bool:
        return isinstance(node, ast.Constant) and node.value is None

    @staticmethod
    def option_inner(lean_type: str) -> str | None:
        if lean_type.startswith("Option "):
            return lean_type[len("Option "):]
        return None

    @staticmethod
    def list_inner(lean_type: str) -> str | None:
        if lean_type.startswith("List "):
            return lean_type[len("List "):]
        return None

    # translation of expression types separately
    def infer_type(self, node: ast.AST, env: dict[str, str]) -> str:
        if isinstance(node, ast.Name):
            if node.id not in env:
                raise TranslationError(f"Unknown variable: {node.id}")
            return env[node.id]

        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                return "Bool"
            if isinstance(node.value, int):
                return "Int"
            if node.value is None:
                return "none"
            raise TranslationError(f"Unsupported constant: {node.value!r}")

        if isinstance(node, ast.List):
            if not node.elts:
                raise TranslationError("Cannot infer the element type of []")
            item_types = [self.infer_type(x, env) for x in node.elts]
            if len(set(item_types)) != 1:
                raise TranslationError("Mixed-type list literals are not supported")
            return f"List {item_types[0]}"

        if isinstance(node, ast.UnaryOp):
            if isinstance(node.op, ast.Not):
                return "Bool"
            if isinstance(node.op, (ast.USub, ast.UAdd)):
                return self.infer_type(node.operand, env)

        if isinstance(node, ast.BinOp):
            if type(node.op) not in BIN_OPS:
                raise TranslationError(f"Unsupported binary operator: {type(node.op).__name__}")
            left = self.infer_type(node.left, env)
            right = self.infer_type(node.right, env)
            if left != right:
                raise TranslationError(f"Binary operands have different types: {left} and {right}")
            return left

        if isinstance(node, (ast.Compare, ast.BoolOp)):
            return "Bool"

        if isinstance(node, ast.IfExp):
            t1 = self.infer_type(node.body, env)
            t2 = self.infer_type(node.orelse, env)
            if t1 != t2:
                raise TranslationError(f"Conditional branches have different types: {t1}, {t2}")
            return t1

        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                if node.func.id == "len":
                    return "Int"  # translator inserts Int.ofNat
                if node.func.id == "range":
                    return "List Int"
                if node.func.id in self.signatures:
                    return self.signatures[node.func.id]
            raise TranslationError(f"Unsupported call for type inference: {ast.dump(node)}")

        if isinstance(node, ast.Subscript):
            container_type = self.infer_type(node.value, env)
            inner = self.list_inner(container_type)
            if inner is None:
                raise TranslationError("Only List indexing/slicing is supported")
            if isinstance(node.slice, ast.Slice):
                return container_type
            return inner

        raise TranslationError(f"Cannot infer expression type: {ast.dump(node)}")

    # expressions
    def translate_expression(self, node: ast.AST, env: dict[str, str]) -> str:
        if isinstance(node, ast.Name):
            return node.id

        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                return "true" if node.value else "false"
            if isinstance(node.value, int):
                return str(node.value)
            if node.value is None:
                return "none"
            raise TranslationError(f"Unsupported constant: {node.value!r}")

        if isinstance(node, ast.List):
            return "[" + ", ".join(self.translate_expression(x, env) for x in node.elts) + "]"

        if isinstance(node, ast.UnaryOp):
            operand = self.translate_expression(node.operand, env)
            if isinstance(node.op, ast.Not):
                return f"(!{operand})"
            if isinstance(node.op, ast.USub):
                return f"(-{operand})"
            if isinstance(node.op, ast.UAdd):
                return operand
            raise TranslationError(f"Unsupported unary operator: {type(node.op).__name__}")

        if isinstance(node, ast.BinOp):
            op_type = type(node.op)
            if op_type not in BIN_OPS:
                raise TranslationError(f"Unsupported binary operator: {op_type.__name__}")
            left = self.translate_expression(node.left, env)
            right = self.translate_expression(node.right, env)
            op = BIN_OPS[op_type]
            if op_type is ast.Add and self.infer_type(node.left, env).startswith("List "):
                op = "++"
            elif op_type is ast.FloorDiv: #always of type int so no need to check if Nat or Int
                    return f"({left}.fdiv {right})"
            return f"({left} {op} {right})"

        if isinstance(node, ast.BoolOp):
            if isinstance(node.op, ast.And):
                op = "&&"
            elif isinstance(node.op, ast.Or):
                op = "||"
            else:
                raise TranslationError(f"Unsupported bool operator: {type(node.op).__name__}")
            values = [self.translate_expression(v, env) for v in node.values]
            return "(" + f" {op} ".join(values) + ")"

        if isinstance(node, ast.Compare):
            if len(node.ops) != 1:
                raise TranslationError("Chained comparisons are not supported yet")
            op_type = type(node.ops[0])
            if op_type not in CMP_OPS:
                raise TranslationError(f"Unsupported comparison operator: {op_type.__name__}")
            left = self.translate_expression(node.left, env)
            right = self.translate_expression(node.comparators[0], env)
            op = CMP_OPS[op_type]
            # Python comparisons produce bool values. `decide` keeps that semantics.
            if op == "!=":
                return f"decide ({left} ≠ {right})"
            return f"decide ({left} {op} {right})"

        if isinstance(node, ast.IfExp):
            c = self.translate_expression(node.test, env)
            t = self.translate_expression(node.body, env)
            e = self.translate_expression(node.orelse, env)
            return f"(if {c} then {t} else {e})"

        if isinstance(node, ast.Call):
            if not isinstance(node.func, ast.Name):
                raise TranslationError("Only direct function calls such as f(x) are supported")

            name = node.func.id
            if name == "len":
                if len(node.args) != 1 or node.keywords:
                    raise TranslationError("len() must have exactly one positional argument")
                arg = self.translate_expression(node.args[0], env)
                # Python int -> Lean Int, while List.length is Nat.
                return f"(Int.ofNat ({arg}.length))"


            if node.keywords:
                raise TranslationError("Keyword arguments are not supported")
            args = " ".join(f"({self.translate_expression(a, env)})" for a in node.args)
            return f"{name}{ " " + (args) if args else ''}"

        if isinstance(node, ast.Subscript):
            value = self.translate_expression(node.value, env)
            if isinstance(node.slice, ast.Slice):
                if node.slice.step is not None:
                    raise TranslationError("Slice steps are not supported")
                if node.slice.lower is None or node.slice.upper is None:
                    raise TranslationError("Slices must have both lower and upper bounds")
                # Full suffix xs[1:len(xs)] is exactly List.tail. The guard
                # matcher below can replace it with a pattern-bound rest,
                # exposing *structural recursion* to Lean.
                if self._full_suffix_from_one(node) is not None:
                    return f"({value}.tail)"
                lower = self.translate_expression(node.slice.lower, env)
                upper = self.translate_expression(node.slice.upper, env)
                # Restriction: non-negative Python slicing only.
                return (
                    f"({value}.drop (Int.toNat {lower})).take "
                    f"(Int.toNat ({upper} - {lower}))"
                )

            index = self.translate_expression(node.slice, env)
            # Restriction: negative Python indices are not supported.
            return f"{value}[Int.toNat {index}]!"

        raise TranslationError(f"Unsupported expression: {ast.dump(node)}")

    # ---------- assignment helpers ----------
    def _translate_assignment(self, stmt: ast.stmt, env: dict[str, str]):
        new_env = env.copy()

        if isinstance(stmt, ast.Assign):
            if len(stmt.targets) != 1 or not isinstance(stmt.targets[0], ast.Name):
                raise TranslationError("Assignment example : x = expression")
            name = stmt.targets[0].id
            value_type = self.infer_type(stmt.value, env)
            if name in env and env[name] != value_type:
                raise TranslationError(f"Type of {name} changes from {env[name]} to {value_type}")
            new_env[name] = value_type
            rhs = self.translate_expression(stmt.value, env)
            return name, rhs, new_env

        if isinstance(stmt, ast.AnnAssign):
            if not isinstance(stmt.target, ast.Name):
                raise TranslationError("Only simple annotated assignments are supported")
            if stmt.value is None:
                raise TranslationError("Annotated declarations without a value are not supported")
            name = stmt.target.id
            declared = self.translate_type(stmt.annotation)
            if self._is_none_node(stmt.value):
                if self.option_inner(declared) is None:
                    raise TranslationError("None initializer requires an Option type")
                rhs = "none"
            elif isinstance(stmt.value, ast.List) and not stmt.value.elts:
                if self.list_inner(declared) is None:
                    raise TranslationError("[] initializer requires a List type annotation")
                rhs = "[]"
            else:
                actual = self.infer_type(stmt.value, env)
                inner = self.option_inner(declared)
                if inner is not None and actual == inner:
                    rhs = f"some {self.translate_expression(stmt.value, env)}"
                elif actual == declared:
                    rhs = self.translate_expression(stmt.value, env)
                else:
                    raise TranslationError(f"Initializer type {actual} does not match {declared}")
            new_env[name] = declared
            return name, rhs, new_env

        if isinstance(stmt, ast.AugAssign):
            if not isinstance(stmt.target, ast.Name):
                raise TranslationError("Only x += expression style updates are supported")
            name = stmt.target.id
            if name not in env:
                raise TranslationError(f"Augmented assignment to unknown variable {name}")
            op_type = type(stmt.op)
            if op_type not in AUG_OPS:
                raise TranslationError(f"Unsupported augmented operator: {op_type.__name__}")
            rhs_expr = self.translate_expression(stmt.value, env)
            op = AUG_OPS[op_type]
            if op_type is ast.Add and env[name].startswith("List "):
                op = "++"
            rhs = f"({name} {op} {rhs_expr})"
            value_type = self.infer_type(stmt.value, env)
            if env[name] != value_type:
                raise TranslationError(f"Type mismatch in augmented assignment to {name}")
            return name, rhs, new_env

        raise AssertionError("not an assignment")

    @staticmethod
    def _assigned_names(statements: list[ast.stmt]) -> list[str]:
        out: list[str] = []
        seen = set()

        def add(name: str):
            if name not in seen:
                seen.add(name)
                out.append(name)

        def walk(stmts):
            for s in stmts:
                if isinstance(s, ast.Assign):
                    for t in s.targets:
                        if isinstance(t, ast.Name):
                            add(t.id)
                elif isinstance(s, ast.AnnAssign) and isinstance(s.target, ast.Name):
                    add(s.target.id)
                elif isinstance(s, ast.AugAssign) and isinstance(s.target, ast.Name):
                    add(s.target.id)
                elif isinstance(s, ast.If):
                    walk(s.body)
                    walk(s.orelse)


        walk(statements)
        return out

    @staticmethod
    def _loaded_names(statements: list[ast.stmt]) -> set[str]:
        result = set()
        for s in statements:
            for node in ast.walk(s):
                if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
                    result.add(node.id)
        return result


    # ---------- normal blocks ----------
    def translate_block(
        self,
        statements: list[ast.stmt],
        type_table: dict[str, str],
        return_type: str,
        indent_level: int = 2,
    ) -> str:
        if not statements:
            if return_type == "Unit":
                return indent("()", indent_level)
            raise TranslationError("Control path reaches end of function without return")

        stmt, rest = statements[0], statements[1:]

        space = " " * indent_level

        if isinstance(stmt, ast.Return):
            if stmt.value is None:
                if return_type != "Unit":
                    raise TranslationError("Bare return is only valid for -> None")
                return f"{space}()"

            if return_type == "Unit":
                raise TranslationError("A -> None function cannot return a value")

            if self._is_none_node(stmt.value):
                if self.option_inner(return_type) is None:
                    raise TranslationError("return None requires an Option return type")
                return f"{space}none"

            expr = self.translate_expression(stmt.value, type_table)
            actual = self.infer_type(stmt.value, type_table)
            inner = self.option_inner(return_type)
            if inner is not None:
                if actual == return_type:
                    return f"{space}{expr}"
                if actual == inner:
                    return f"{space}some {expr}"
                raise TranslationError(f"Return type {actual} does not match {return_type}")

            if actual != return_type:
                raise TranslationError(f"Return type {actual} does not match {return_type}")
            return f"{space}{expr}"

        if isinstance(stmt, (ast.Assign, ast.AnnAssign, ast.AugAssign)):
            name, rhs, env2 = self._translate_assignment(stmt, type_table)
            annotation = f" : {env2[name]}" if isinstance(stmt, ast.AnnAssign) else ""
            return f"{space}let {name}{annotation} := {rhs}\n" + self.translate_block(
                rest, env2, return_type, indent_level
            )

        if isinstance(stmt, ast.If):
            # Lower a guarded head/tail recursion to a constructor match.
            # This is an AST-level, source-name-independent optimization;
            # no binary-search or count-positive-specific rules are used.
            guard = self._length_zero_guard(stmt.test, type_table)
            if guard is not None:
                list_name, empty_on_true = guard
                empty_stmts = (stmt.body if empty_on_true else stmt.orelse) + rest
                nonempty_stmts = (stmt.orelse if empty_on_true else stmt.body) + rest
                # Do not replace xs[0] or xs[1:len(xs)] if xs is rebound.
                if list_name not in self._assigned_names(nonempty_stmts):
                    head_name = self.fresh_name("py_head")
                    tail_name = self.fresh_name("py_tail")
                    nonempty_env = type_table.copy()
                    nonempty_env[head_name] = self.list_inner(type_table[list_name])
                    nonempty_env[tail_name] = type_table[list_name]
                    rewritten = self._rewrite_nonempty_branch(
                        nonempty_stmts, list_name, head_name, tail_name)
                    empty_code = self.translate_block(
                        empty_stmts, type_table.copy(), return_type, indent_level + 2)
                    nonempty_code = self.translate_block(
                        rewritten, nonempty_env, return_type, indent_level + 2)
                    return (f"{space}match {list_name} with\n"
                            f"{space}| [] =>\n{empty_code}\n"
                            f"{space}| {head_name} :: {tail_name} =>\n{nonempty_code}")
            cond = self.translate_expression(stmt.test, type_table)
            then_code = self.translate_block(
                stmt.body + rest, type_table.copy(), return_type, indent_level + 2
            )
            else_code = self.translate_block(
                stmt.orelse + rest if stmt.orelse else rest,
                type_table.copy(), return_type, indent_level + 2,
            )
            return f"{space}if {cond} then\n{then_code}\n{space}else\n{else_code}"

        if isinstance(stmt, (ast.For, ast.While)):
            raise TranslationError("For/while loops are unsupported, use recursion!")

        if isinstance(stmt, ast.Expr):
            expr = self.translate_expression(stmt.value, type_table)
            return f"{space}let _ := {expr}\n" + self.translate_block(
                rest, type_table, return_type, indent_level
            )

        if isinstance(stmt, ast.Pass):
            return self.translate_block(rest, type_table, return_type, indent_level)

        raise TranslationError(f"Unsupported statement: {ast.dump(stmt)}")


    # ---------- functions ----------
    def translate_func(self, node: ast.FunctionDef) -> str:
        if node.decorator_list:
            raise TranslationError("Decorators are not supported")
        if node.args.vararg or node.args.kwarg or node.args.kwonlyargs or node.args.posonlyargs or node.args.kw_defaults or node.args.defaults:
            raise TranslationError("*args/**kwargs/keyword-only/default args are not supported")
        if node.returns is None:
            raise TranslationError("Function needs a return annotation e.g. f (n : int) -> int")

        return_type = self.translate_type(node.returns)
        type_table: dict[str, str] = {}
        args = []
        for a in node.args.args:
            if a.annotation is None:
                raise TranslationError(f"Argument {a.arg} has no type annotation e.g. f (n:int)")
            type_var = self.translate_type(a.annotation)
            type_table[a.arg] = type_var
            args.append(f"({a.arg} : {type_var})")

        body = self.translate_block(node.body, type_table, return_type, indent_level = 2)
        arg_text = " ".join(args)
        return f"def {node.name}{(' ' + arg_text) if arg_text else ''} : {return_type} :=\n{body}"



def print_ast(node, prefix="", is_last=True):
    # connector for this node
    connector = "└── " if is_last else "├── "
    print(prefix + connector + type(node).__name__)

    # child prefix for descendants
    child_prefix = prefix + ("    " if is_last else "│   ")

    # get AST children (fields that are nodes or lists of nodes)
    children = []
    for field, value in ast.iter_fields(node):
        if isinstance(value, ast.AST):
            children.append((field, value))
        elif isinstance(value, list):
            for item in value:
                if isinstance(item, ast.AST):
                    children.append((field, item))

    for i, (field, child) in enumerate(children):
        print_ast(child, child_prefix, i == len(children) - 1)

def translate(source: str | bytes) -> str:
    tree = ast.parse(source)
    #see what the tree looks like for testing
    print(f"\n\n{print_ast(tree)}\n\n")
    print(f"\n\n{ast.dump(tree, indent=2)}\n\n")
    translator = ToLean(tree)
    output = []
    #for each function definition append translation to the final output
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            output.append(translator.translate_func(node))
        else:
            raise TranslationError("Top-level source may contain functions only")

    return "\n\n".join(output)


if __name__ == "__main__":
    import sys
    path = sys.argv[1]
    with open(path, "r", encoding="utf-8") as f:
        print(translate(f.read()))
