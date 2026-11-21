"""Conservative AST audit for the Python subset currently handled by proto.py.

This is a *risk audit*, not a machine-checked translation-correctness proof.
An ERROR identifies an operation for which the current translator visibly changes
Python semantics. REVIEW means source-level equivalence is not established and
requires differential tests or stronger proof obligations.
"""
from __future__ import annotations

import ast
from dataclasses import asdict, dataclass


@dataclass(frozen=True)
class Issue:
    severity: str  # ERROR or REVIEW
    code: str
    line: int
    column: int
    message: str

    def to_dict(self) -> dict:
        return asdict(self)


def _integer_constant(node: ast.AST | None) -> int | None:
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        child = _integer_constant(node.operand)
        if child is not None:
            return child if isinstance(node.op, ast.UAdd) else -child
    return None


def _is_length_of(node: ast.AST | None, variable: str) -> bool:
    return (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
            and node.func.id == 'len' and not node.keywords
            and len(node.args) == 1 and isinstance(node.args[0], ast.Name)
            and node.args[0].id == variable)


def _safe_literal_slice(sl: ast.Slice, variable: str | None) -> bool:
    """Simple slices whose Python negative-index normalization is not required."""
    lo = _integer_constant(sl.lower)
    hi = _integer_constant(sl.upper)
    if sl.step is not None or lo is None or lo < 0:
        return False
    if hi is not None:
        return hi >= 0
    return variable is not None and _is_length_of(sl.upper, variable)


def audit_python(source: str) -> dict:
    root = ast.parse(source)
    problems: list[Issue] = []

    def add(severity: str, code: str, node: ast.AST, message: str) -> None:
        problems.append(Issue(severity, code, getattr(node, 'lineno', 0),
                              getattr(node, 'col_offset', 0), message))

    # Visit executable statements only. Type annotations like `list[int]`
    # are also ast.Subscript nodes, but they do not index a runtime list.
    body_nodes = [child for function in root.body
                  if isinstance(function, (ast.FunctionDef, ast.AsyncFunctionDef))
                  for statement in function.body for child in ast.walk(statement)]
    # Annotated assignments are executable statements, but their *type*
    # annotation (e.g. `pushed: list[int]`) is not list indexing.
    annotation_nodes = {id(child) for function in root.body
                        if isinstance(function, (ast.FunctionDef, ast.AsyncFunctionDef))
                        for statement in ast.walk(function)
                        if isinstance(statement, ast.AnnAssign)
                        for child in ast.walk(statement.annotation)}
    for node in body_nodes:
        if id(node) in annotation_nodes:
            continue
        if isinstance(node, ast.Subscript):
            name = node.value.id if isinstance(node.value, ast.Name) else None
            if isinstance(node.slice, ast.Slice):
                sl = node.slice
                lo, hi = _integer_constant(sl.lower), _integer_constant(sl.upper)
                if (lo is not None and lo < 0) or (hi is not None and hi < 0):
                    add('ERROR', 'NEGATIVE_SLICE_BOUND', node,
                        'Python negative slice bounds count from list end; current Lean Int.toNat mapping does not.')
                elif sl.step is not None:
                    # Current translator already raises for this operation.
                    add('ERROR', 'UNSUPPORTED_SLICE_STEP', node,
                        'Slice steps are not supported by the current translator.')
                elif sl.lower is None or sl.upper is None:
                    add('ERROR', 'UNSUPPORTED_OPEN_SLICE', node,
                        'Open-ended slices are not supported by the current translator.')
                elif not _safe_literal_slice(sl, name):
                    add('REVIEW', 'DYNAMIC_SLICE_BOUND', node,
                        'Dynamic slice bounds may become negative; Python and Lean Int.toNat then disagree.')
            else:
                idx = _integer_constant(node.slice)
                if idx is not None and idx < 0:
                    add('ERROR', 'NEGATIVE_LIST_INDEX', node,
                        'Python negative indexing counts from the end; Int.toNat turns negative integers into zero.')
                else:
                    add('REVIEW', 'INDEX_NOT_PROVEN_IN_BOUNDS', node,
                        'Python raises IndexError for out-of-range indexing; Lean List.get! has different behavior. '
                        'An explicit nonempty/bounds invariant or a runtime comparison is needed.')
        elif isinstance(node, ast.BinOp) and isinstance(node.op, (ast.FloorDiv, ast.Mod)):
            denominator = _integer_constant(node.right)
            if denominator == 0:
                add('ERROR', 'DIVISION_BY_ZERO', node,
                    'Python raises ZeroDivisionError; Lean total arithmetic operators need not raise.')
            elif denominator is None:
                add('REVIEW', 'POSSIBLE_DIVISION_BY_ZERO', node,
                    'Check that the divisor is nonzero across the intended input domain.')
    issues = [problem.to_dict() for problem in problems]
    return {
        'auditor': 'AST semantic risk audit (NOT a formal equivalence proof)',
        'status': 'blocked' if any(p.severity == 'ERROR' for p in problems)
                  else 'needs_review' if problems else 'no_known_risks',
        'issue_count': len(issues),
        'issues': issues,
        'limitations': [
            'Only checks selected Python indexing, slicing, and division risks.',
            'No known risk does NOT establish Python/Lean equivalence.',
            'Some REVIEW warnings are conservative: a containing branch may establish safety.',
        ],
    }


def enforce(source: str, *, strict: bool = False) -> dict:
    report = audit_python(source)
    blocking = [x for x in report['issues']
                if x['severity'] == 'ERROR' or strict]
    if blocking:
        detail = '; '.join(f"L{x['line']} {x['code']}" for x in blocking)
        raise ValueError(f'Python-to-Lean semantic gate rejected source: {detail}')
    return report


if __name__ == '__main__':
    import argparse
    import json
    from pathlib import Path
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('python_file', type=Path)
    parser.add_argument('--strict', action='store_true', help='Also block uncertain semantics')
    args = parser.parse_args()
    src = args.python_file.read_text(encoding='utf-8')
    result = audit_python(src)
    print(json.dumps(result, indent=2))
    enforce(src, strict=args.strict)
