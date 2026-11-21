import re
import requests

LOOGLE_URL = 'https://loogle.lean-lang.org/json'
_LOOGLE_SESSION = requests.Session()
LOOGLE_MAX_QUERIES = 32
LOOGLE_MAX_RESULTS_PER_QUERY = 8
LOOGLE_MAX_LLM_CANDIDATES = 6

def search_mathlib(query: str, max_results: int=LOOGLE_MAX_RESULTS_PER_QUERY) -> list[dict]:
    query = query.strip()
    if not query:
        return []
    try:
        response = _LOOGLE_SESSION.get(LOOGLE_URL, params={'q': query}, timeout=15)
        response.raise_for_status()
        data = response.json()
    except Exception as exc:
        print(f'Loogle search failed for:\n{query}\nERROR: {exc}')
        return []
    results = []
    for hit in data.get('hits', [])[:max_results]:
        results.append({'name': hit.get('name', ''), 'type': hit.get('type', ''), 'module': hit.get('module', '')})
    return results

def extract_goals_from_state(state: str) -> list[str]:
    goals = []
    lines = state.splitlines()
    for i, line in enumerate(lines):
        if '⊢' not in line:
            continue
        goal = line.split('⊢', 1)[1].strip()
        continuation = []
        for next_line in lines[i + 1:]:
            stripped = next_line.strip()
            if not stripped:
                break
            if re.match('^(target|arr|mid|h\\w+|case)\\b', stripped):
                break
            continuation.append(stripped)
        if continuation:
            goal += ' ' + ' '.join(continuation)
        goals.append(goal)
    return goals

def abstract_goal(goal: str) -> str:
    """Abstract the current binary-search variables for reusable Loogle queries.

    This is deliberately conservative: it only abstracts the known `arr.length`
    expression and `target` variable. It does not rewrite arbitrary identifiers
    or change the mathematical structure of the goal.
    """
    result = goal
    result = re.sub('\\bInt\\.ofNat\\s+arr\\.length\\b', 'Int.ofNat ?n1', result)
    result = re.sub('\\bInt\\.ofNat\\s*\\(\\s*arr\\.length\\s*\\)', 'Int.ofNat ?n1', result)
    result = re.sub('\\(\\s*↑\\s*arr\\.length\\s*\\)', '(Int.ofNat ?n1)', result)
    result = re.sub("(?<![A-Za-z0-9_'])↑\\s*\\(\\s*arr\\.length\\s*\\)", 'Int.ofNat ?n1', result)
    result = re.sub("(?<![A-Za-z0-9_'])↑arr\\.length\\b", 'Int.ofNat ?n1', result)
    result = re.sub('\\barr\\.length\\b', '?n1', result)
    result = re.sub('\\btarget\\b', '?target', result)
    return result

def extract_constants(goal: str) -> list[str]:
    constants = re.findall("\\b[A-Z][A-Za-z0-9_']*(?:\\.[A-Za-z0-9_']+)+", goal)
    result = []
    for constant in constants:
        if constant not in result:
            result.append(constant)
    return result
extract_loogle_constants = extract_constants
FIELD_METHOD_MAP = {'fdiv': 'Int.fdiv', 'toNat': 'Int.toNat', 'natAbs': 'Int.natAbs'}

def extract_loogle_method_names(goal: str) -> list[str]:
    methods = re.findall("\\.([A-Za-z_][A-Za-z0-9_']*)", goal)
    result = []
    for method in methods:
        if method not in result:
            result.append(method)
    return result

def extract_field_methods(goal: str) -> list[tuple[str, str]]:
    methods = extract_loogle_method_names(goal)
    result = []
    for method in methods:
        canonical = FIELD_METHOD_MAP.get(method)
        if canonical is None:
            continue
        result.append((method, canonical))
    return result

def detect_main_relation(goal: str) -> str | None:
    if '≤' in goal:
        return 'le'
    if '≥' in goal:
        return 'ge'
    if '≠' in goal:
        return 'ne'
    if '<' in goal:
        return 'lt'
    if '>' in goal:
        return 'gt'
    if '=' in goal:
        return 'eq'
    return None

def related_conclusion_filters(relation: str | None) -> list[str]:
    if relation == 'lt':
        return ['|- _ < _', '|- _ ≤ _']
    if relation == 'le':
        return ['|- _ ≤ _', '|- _ < _']
    if relation == 'gt':
        return ['|- _ > _', '|- _ ≥ _']
    if relation == 'ge':
        return ['|- _ ≥ _', '|- _ > _']
    if relation == 'eq':
        return ['|- _ = _']
    if relation == 'ne':
        return ['|- _ ≠ _']
    return ['|- _ : Prop']

def add_unique(values: list[str], value: str) -> None:
    value = (value or '').strip()
    if value and value not in values:
        values.append(value)

def _has_fdiv_nat_cast(goal: str) -> bool:
    return bool(re.search('\\(\\s*Int\\.ofNat\\s+\\?n\\d+\\s*\\)\\.fdiv\\s+[0-9]+', goal))

def _has_fdiv_plus_one(goal: str) -> bool:
    """Detect the exact `Int.fdiv ... + 1` shape used in the right branch."""
    return bool(re.search('\\.fdiv\\s+[0-9]+\\s*\\+\\s*1\\b', goal))

def _strip_one_outer_parenthesis_pair(expression: str) -> str:
    expression = expression.strip()
    while expression.startswith('(') and expression.endswith(')'):
        depth = 0
        closes_at_end = False
        for index, char in enumerate(expression):
            if char == '(':
                depth += 1
            elif char == ')':
                depth -= 1
                if depth == 0:
                    closes_at_end = index == len(expression) - 1
                    break
        if not closes_at_end:
            break
        expression = expression[1:-1].strip()
    return expression

def _has_top_level_add_one(expression: str) -> bool:
    expression = _strip_one_outer_parenthesis_pair(expression)
    depth = 0
    for index, char in enumerate(expression):
        if char == '(':
            depth += 1
        elif char == ')':
            depth = max(0, depth - 1)
        elif char == '+' and depth == 0:
            return expression[index + 1:].strip() == '1'
    return False

def _extract_function_argument(text: str, function_name: str) -> str | None:
    """Extract the first balanced parenthesized argument of a Lean function."""
    match = re.search(re.escape(function_name) + '\\s*\\(', text)
    if not match:
        return None
    start = match.end()
    depth = 1
    for index in range(start, len(text)):
        if text[index] == '(':
            depth += 1
        elif text[index] == ')':
            depth -= 1
            if depth == 0:
                return text[start:index]
    return None

def _has_outer_toNat_plus_one(goal: str) -> bool:
    """Detect x + 1 as the *outer argument* of Int.toNat.

    Lean pretty-prints both `Int.toNat (x + 1)` and `(x + 1).toNat`.
    The previous implementation only recognized the prefix spelling, causing
    an unrelated Nat.div_lt_self plan for the positivity goal in the real log.
    """
    argument = _extract_function_argument(goal, 'Int.toNat')
    if argument is not None and _has_top_level_add_one(argument):
        return True

    # Work backwards from each postfix `.toNat` to its matching `(`.
    for match in re.finditer(r"\.toNat\b", goal):
        index = match.start() - 1
        while index >= 0 and goal[index].isspace():
            index -= 1
        if index < 0 or goal[index] != ')':
            continue
        depth = 0
        for opening in range(index, -1, -1):
            if goal[opening] == ')':
                depth += 1
            elif goal[opening] == '(':
                depth -= 1
                if depth == 0:
                    if _has_top_level_add_one(goal[opening + 1:index]):
                        return True
                    break
    return False

def _has_toNat_subtraction(goal: str) -> bool:
    return 'toNat' in goal and '-' in goal

def _plan_step(step_id: str, lemma: str, action: str, direction: str, suggested_tactic: str, expected_before: str, expected_after: str, depends_on: list[str] | None=None, requires: list[str] | None=None, rationale: str='') -> dict:
    return {'id': step_id, 'lemma': lemma, 'action': action, 'direction': direction, 'suggested_tactic': suggested_tactic, 'expected_before': expected_before, 'expected_after': expected_after, 'depends_on': list(depends_on or []), 'requires': list(requires or []), 'rationale': rationale}

def build_proof_transformation_plan(goal: str) -> list[dict]:
    """Build a dependency-ordered transformation plan for a goal.

    `goal` should normally be the abstracted goal produced by `abstract_goal`.
    The function is intentionally specific to the Int/Nat termination goals
    currently generated by the binary-search pipeline.
    """
    plan: list[dict] = []
    has_fdiv = _has_fdiv_nat_cast(goal)
    has_to_nat = 'toNat' in goal
    has_subtraction = _has_toNat_subtraction(goal)
    has_fdiv_plus_one = _has_fdiv_plus_one(goal)
    outer_to_nat_plus_one = _has_outer_toNat_plus_one(goal)
    relation = detect_main_relation(goal)

    def add(step: dict) -> None:
        if not any((existing['id'] == step['id'] for existing in plan)):
            plan.append(step)
    if has_fdiv:
        add(_plan_step(step_id='fdiv_to_nat_div', lemma='Int.ofNat_fdiv', action='rewrite', direction='reverse', suggested_tactic='rw [← Int.ofNat_fdiv]', expected_before='(Int.ofNat n).fdiv k', expected_after='Int.ofNat (n / k)', rationale='Int.ofNat_fdiv states ↑(m / n) = (↑m).fdiv ↑n. Use the reverse direction to remove fdiv and expose Nat.div.'))
    if has_subtraction:
        if has_fdiv_plus_one:
            add(_plan_step(step_id='natcast_add_one', lemma='Int.natCast_add_one', action='rewrite', direction='reverse', suggested_tactic='rw [← Int.natCast_add_one]', expected_before='Int.ofNat (n / k) + 1', expected_after='Int.ofNat (n / k + 1)', depends_on=['fdiv_to_nat_div'] if has_fdiv else [], rationale='The theorem states ↑(n + 1) = ↑n + 1. Its reverse direction converts the Int addition into a single Nat cast so Int.toNat_sub can match.'))
        add(_plan_step(step_id='toNat_sub_to_nat_sub', lemma='Int.toNat_sub', action='rewrite', direction='forward', suggested_tactic='rw [Int.toNat_sub]', expected_before='(Int.ofNat m - Int.ofNat n).toNat', expected_after='m - n', depends_on=['natcast_add_one'] if has_fdiv_plus_one else ['fdiv_to_nat_div'] if has_fdiv else [], rationale='After both operands are expressed as Nat casts, Int.toNat_sub converts the truncated Int subtraction into Nat subtraction.'))
        add(_plan_step(step_id='nat_sub_lt', lemma='Nat.sub_lt', action='apply', direction='direct', suggested_tactic='apply Nat.sub_lt', expected_before='m - n < m', expected_after='0 < m and 0 < n', depends_on=['toNat_sub_to_nat_sub'], requires=['0 < minuend', '0 < subtrahend'], rationale='Nat.sub_lt proves m - n < m from positivity of both the minuend and subtrahend.'))
    elif has_to_nat and has_fdiv:
        if outer_to_nat_plus_one:
            add(_plan_step(step_id='toNat_natcast_add_one', lemma='Int.toNat_natCast_add_one', action='rewrite', direction='forward', suggested_tactic='rw [Int.toNat_natCast_add_one]', expected_before='(Int.ofNat n + 1).toNat', expected_after='n + 1', depends_on=['fdiv_to_nat_div'], rationale='After the fdiv bridge, Int.toNat sees a Nat cast plus one; this theorem reduces it directly to Nat.'))
            add(_plan_step(step_id='nat_zero_lt_succ', lemma='Nat.zero_lt_succ', action='apply', direction='direct', suggested_tactic='exact Nat.zero_lt_succ _', expected_before='0 < n + 1', expected_after='True', depends_on=['toNat_natcast_add_one'], rationale='Every natural-number successor is positive.'))
        else:
            add(_plan_step(step_id='toNat_natcast', lemma='Int.toNat_natCast', action='rewrite', direction='forward', suggested_tactic='rw [Int.toNat_natCast]', expected_before='(Int.ofNat n).toNat', expected_after='n', depends_on=['fdiv_to_nat_div'], rationale='Remove Int.toNat from a natural-number cast.'))
            if relation == 'lt':
                add(_plan_step(step_id='nat_div_lt_self', lemma='Nat.div_lt_self', action='apply', direction='direct', suggested_tactic='apply Nat.div_lt_self', expected_before='n / k < n', expected_after='0 < n and 1 < k', depends_on=['toNat_natcast'], requires=['0 < n', '1 < divisor'], rationale='After normalizing fdiv and toNat, the goal is the standard Nat division bound.'))
    elif has_fdiv and (not has_to_nat):
        cast_count = goal.count('Int.ofNat')
        if cast_count >= 2 and relation in {'lt', 'le'}:
            relation_lemma = 'Int.ofNat_lt' if relation == 'lt' else 'Int.ofNat_le'
            relation_tactic = 'rw [Int.ofNat_lt]' if relation == 'lt' else 'rw [Int.ofNat_le]'
            add(_plan_step(step_id='ofNat_relation_to_nat', lemma=relation_lemma, action='rewrite', direction='iff-forward', suggested_tactic=relation_tactic, expected_before='Int.ofNat m < Int.ofNat n', expected_after='m < n', depends_on=['fdiv_to_nat_div'], rationale='Convert the relation between two Nat casts in Int into the corresponding Nat relation.'))
            division_lemma = 'Nat.div_lt_self' if relation == 'lt' else 'Nat.div_le_self'
            division_tactic = 'apply Nat.div_lt_self' if relation == 'lt' else 'exact Nat.div_le_self _ _'
            add(_plan_step(step_id='nat_div_bound', lemma=division_lemma, action='apply', direction='direct', suggested_tactic=division_tactic, expected_before='n / k < n' if relation == 'lt' else 'n / k ≤ n', expected_after='0 < n and 1 < k' if relation == 'lt' else 'True', depends_on=['ofNat_relation_to_nat'], requires=['0 < n', '1 < divisor'] if relation == 'lt' else [], rationale='Apply the corresponding Nat division bound.'))
    if re.search('0\\s*≤\\s*(?:Int\\.ofNat|↑)', goal):
        add(_plan_step(step_id='natcast_nonneg', lemma='Int.natCast_nonneg', action='exact', direction='direct', suggested_tactic='exact Int.natCast_nonneg _', expected_before='0 ≤ Int.ofNat n', expected_after='True', rationale='A Nat cast into Int is nonnegative.'))
    for index, step in enumerate(plan, start=1):
        step['order'] = index
    return plan

def infer_fdiv_transformation(goal: str) -> dict | None:
    if not _has_fdiv_nat_cast(goal):
        return None
    return {'name': 'Int.ofNat_fdiv normalization', 'kind': 'bridge', 'operation': 'Int.fdiv -> Nat.div', 'rewrite_direction': 'reverse', 'suggested_tactic': 'rw [← Int.ofNat_fdiv]', 'description': 'Int.ofNat_fdiv states ↑(m / n) = (↑m).fdiv ↑n. Use the reverse rewrite direction to turn Int.fdiv on a Nat cast into a Nat.div cast.', 'lemmas': ['Int.ofNat_fdiv'], 'queries': ['"ofNat_fdiv"', 'Int.fdiv, |- _ = _, ⊢ (_ : Prop)', 'Int.fdiv, |- _ < _, ⊢ (_ : Prop)', 'Int.fdiv, |- _ ≤ _, ⊢ (_ : Prop)']}

def infer_toNat_transformation(goal: str) -> dict | None:
    if 'toNat' not in goal:
        return None
    lemmas: list[str] = []
    queries: list[str] = []
    if _has_toNat_subtraction(goal):
        if _has_fdiv_plus_one(goal):
            lemmas.append('Int.natCast_add_one')
            queries.append('"natCast_add_one"')
        lemmas.append('Int.toNat_sub')
        queries.extend(['"toNat_sub"', 'Int.toNat_sub'])
    elif _has_outer_toNat_plus_one(goal):
        lemmas.append('Int.toNat_natCast_add_one')
        queries.extend(['"toNat_natCast_add_one"', 'Int.toNat_natCast_add_one'])
    elif _has_fdiv_nat_cast(goal):
        lemmas.append('Int.toNat_natCast')
        queries.extend(['"toNat_natCast"', 'Int.toNat_natCast'])
    queries.extend(['Int.toNat, |- _ = _, ⊢ (_ : Prop)', 'Int.toNat, |- _ < _, ⊢ (_ : Prop)', 'Int.toNat, |- _ ≤ _, ⊢ (_ : Prop)'])
    return {'name': 'Int.toNat normalization', 'kind': 'bridge', 'operation': 'Int.toNat', 'description': 'Normalize Int.toNat only after the argument has the required Nat-cast shape. For subtraction, normalize the +1 subtrahend first, then apply Int.toNat_sub.', 'lemmas': list(dict.fromkeys(lemmas)), 'queries': list(dict.fromkeys(queries))}


def infer_int_floor_division_bounds(goal: str) -> dict | None:
    """Find BOTH bounds of integer floor division for non-cast operands.

    For k > 0, the complementary inequalities are
        k * (a.fdiv k) <= a
        a < k * (a.fdiv k) + k.
    A single lower-side inequality does not establish both sides of an
    interval bound. Names are only surfaced as evidence if Loogle actually
    returns them with exact signatures.
    """
    if '.fdiv' not in goal or _has_fdiv_nat_cast(goal) or 'toNat' in goal:
        return None
    if detect_main_relation(goal) not in {'lt', 'le', 'gt', 'ge'}:
        return None
    return {
        'name': 'Two-sided Int.fdiv bounds',
        'kind': 'two-sided-bound',
        'operation': 'Int.fdiv',
        'description': (
            'For a positive divisor k, prove BOTH floor-division bounds: '
            'k * (a.fdiv k) ≤ a, and a < k * (a.fdiv k) + k. '
            'The first is insufficient to prove a lower bound on a.fdiv k; '
            'the second is needed. Do not infer the reverse inequality by omega. '
            'Only use declarations whose exact signatures Loogle retrieves.'
        ),
        'lemmas': ['Int.mul_fdiv_self_le', 'Int.lt_mul_fdiv_self_add'],
        'queries': [
            'Int.mul_fdiv_self_le',
            'Int.lt_mul_fdiv_self_add',
            '"mul_fdiv_self_le"',
            '"lt_mul_fdiv_self_add"',
        ],
    }


def infer_nat_cast_relation_transformation(goal: str) -> dict | None:
    if 'Int.ofNat' not in goal or 'fdiv' in goal or 'toNat' in goal:
        return None
    if goal.count('Int.ofNat') < 2:
        return None
    relation = detect_main_relation(goal)
    lemma_by_relation = {'lt': 'Int.ofNat_lt', 'le': 'Int.ofNat_le', 'eq': 'Int.ofNat_inj'}
    lemma = lemma_by_relation.get(relation)
    if lemma is None:
        return None
    return {'name': 'Int.ofNat relation normalization', 'kind': 'bridge', 'operation': 'Int.ofNat', 'description': 'Convert a relation between two Nat casts into the matching Nat relation. This rule is excluded from mixed fdiv/toNat goals.', 'lemmas': [lemma], 'queries': [lemma, f'''"{lemma.split('.')[-1]}"''', 'Int.ofNat, |- _ < _, ⊢ (_ : Prop)', 'Int.ofNat, |- _ ≤ _, ⊢ (_ : Prop)', 'Int.ofNat, |- _ = _, ⊢ (_ : Prop)']}

def infer_nat_division_transformation(goal: str) -> dict | None:
    has_fdiv_bridge = _has_fdiv_nat_cast(goal)
    has_explicit_nat_div = 'Nat.div' in goal or bool(re.search('\\?n\\d+\\s*/\\s*[0-9]+', goal))
    if not (has_fdiv_bridge or has_explicit_nat_div):
        return None
    if _has_toNat_subtraction(goal) or _has_outer_toNat_plus_one(goal):
        return None
    relation = detect_main_relation(goal)
    lemmas: list[str] = []
    queries: list[str] = []
    if relation == 'lt':
        lemmas.append('Nat.div_lt_self')
        queries.extend(['"div_lt_self"', 'Nat.div_lt_self'])
    elif relation == 'le':
        lemmas.append('Nat.div_le_self')
        queries.extend(['"div_le_self"', 'Nat.div_le_self'])
    if not lemmas:
        return None
    queries.extend(['Nat.div, |- _ < _, ⊢ (_ : Prop)', 'Nat.div, |- _ ≤ _, ⊢ (_ : Prop)'])
    return {'name': 'Nat.div normalization', 'kind': 'domain-change', 'operation': 'Nat.div', 'description': 'After Int.ofNat_fdiv and any required Int.toNat/cast bridges, apply the matching Nat division bound. Check its positivity and divisor side conditions against the tactic state.', 'lemmas': lemmas, 'queries': list(dict.fromkeys(queries))}

def infer_nat_subtraction_transformation(goal: str) -> dict | None:
    if not _has_toNat_subtraction(goal):
        return None
    lemmas = []
    queries = []
    if _has_fdiv_plus_one(goal):
        lemmas.append('Int.natCast_add_one')
        queries.extend(['"natCast_add_one"', 'Int.natCast_add_one'])
    lemmas.extend(['Int.toNat_sub', 'Nat.sub_lt'])
    queries.extend(['"toNat_sub"', 'Int.toNat_sub', '"sub_lt"', 'Nat.sub_lt', 'Nat.sub, |- _ < _, ⊢ (_ : Prop)'])
    return {'name': 'Int.toNat subtraction -> Nat subtraction', 'kind': 'bridge-and-bound', 'operation': 'Int.toNat_sub / Nat.sub', 'description': 'For a subtraction containing fdiv + 1, first rewrite fdiv to Nat.div, then use Int.natCast_add_one in reverse to cast the subtrahend, then Int.toNat_sub, and finally Nat.sub_lt.', 'lemmas': list(dict.fromkeys(lemmas)), 'queries': list(dict.fromkeys(queries))}

def infer_nat_cast_nonneg_transformation(goal: str) -> dict | None:
    if not re.search('0\\s*≤\\s*(?:Int\\.ofNat|↑)', goal):
        return None
    return {'name': 'Int.ofNat nonnegativity', 'kind': 'bridge', 'operation': 'Int.ofNat', 'description': 'A natural-number cast into Int is nonnegative.', 'lemmas': ['Int.natCast_nonneg'], 'queries': ['"natCast_nonneg"', 'Int.natCast_nonneg']}

def infer_proof_transformations(goal: str) -> list[dict]:
    transformations = []
    infer_functions = (infer_fdiv_transformation, infer_toNat_transformation, infer_int_floor_division_bounds, infer_nat_cast_relation_transformation, infer_nat_division_transformation, infer_nat_subtraction_transformation, infer_nat_cast_nonneg_transformation)
    seen = set()
    for infer_function in infer_functions:
        transformation = infer_function(goal)
        if transformation is None:
            continue
        name = transformation.get('name')
        if name not in seen:
            transformations.append(transformation)
            seen.add(name)
    return transformations

def build_transformation_queries(transformations: list[dict], proof_plan: list[dict] | None=None) -> list[str]:
    """Build exact declaration searches in proof dependency order."""
    queries: list[str] = []
    for step in proof_plan or []:
        add_unique(queries, step.get('lemma', ''))
    for transformation in transformations:
        for lemma in transformation.get('lemmas', []):
            add_unique(queries, lemma)
    for transformation in transformations:
        for lemma in transformation.get('lemmas', []):
            leaf = lemma.split('.')[-1]
            add_unique(queries, f'"{leaf}"')
    for transformation in transformations:
        for query in transformation.get('queries', []):
            add_unique(queries, query)
    return queries

def build_loogle_queries(exact_goal: str, abstracted_goal: str) -> tuple[list[str], list[dict]]:
    """Generate exact, transformation-aware, then broad Loogle queries."""
    queries: list[str] = []
    transformations = infer_proof_transformations(abstracted_goal)
    proof_plan = build_proof_transformation_plan(abstracted_goal)

    def add(query: str) -> None:
        add_unique(queries, query)
    for query in build_transformation_queries(transformations, proof_plan):
        add(query)
    add(f'|- {exact_goal}')
    if abstracted_goal != exact_goal:
        add(f'|- {abstracted_goal}')
    for transformation in transformations:
        for query in transformation.get('queries', []):
            add(query)
    field_methods = extract_field_methods(abstracted_goal)
    relation = detect_main_relation(abstracted_goal)
    conclusion_filters = related_conclusion_filters(relation)
    for _, canonical in field_methods:
        for conclusion in conclusion_filters:
            add(f'{canonical}, {conclusion}, ⊢ (_ : Prop)')
    for constant in extract_loogle_constants(abstracted_goal):
        for conclusion in conclusion_filters:
            add(f'{constant}, {conclusion}, ⊢ (_ : Prop)')
    return (queries[:LOOGLE_MAX_QUERIES], transformations)

def _extract_type_conclusion(type_text: str) -> str:
    """Extract the portion after the first top-level binder/type colon."""
    if not type_text:
        return ''
    depths = {'(': 0, '{': 0, '[': 0}
    closing = {')': '(', '}': '{', ']': '['}
    for index, char in enumerate(type_text):
        if char in depths:
            depths[char] += 1
        elif char in closing:
            opener = closing[char]
            depths[opener] = max(0, depths[opener] - 1)
        elif char == ':' and all((value == 0 for value in depths.values())):
            return type_text[index + 1:].strip()
    return type_text.strip()

def _is_proposition_like(type_text: str) -> bool:
    """Best-effort check based on the declaration's conclusion, not its binders."""
    conclusion = _extract_type_conclusion(type_text)
    if not conclusion:
        return False
    proposition_markers = (' ≤ ', ' ≥ ', ' < ', ' > ', ' = ', ' ≠ ', ' ∧ ', ' ∨ ', ' ↔ ', '¬', 'True', 'False', 'Exists', 'Prop', '∀')
    padded = f' {conclusion} '
    return any((marker in padded for marker in proposition_markers))

def _normalise_lemma_name(name: str) -> str:
    return (name or '').strip().strip('"').strip()

def _transformation_lemma_map(transformations: list[dict]) -> dict[str, list[str]]:
    """Map exact lemma names to the transformations that recommend them."""
    mapping: dict[str, list[str]] = {}
    for transformation in transformations:
        transformation_name = transformation.get('name', 'unnamed transformation')
        for lemma in transformation.get('lemmas', []):
            lemma = _normalise_lemma_name(lemma)
            if not lemma:
                continue
            names = mapping.setdefault(lemma, [])
            if transformation_name not in names:
                names.append(transformation_name)
    return mapping

def _query_relevance(query: str, exact_goal: str, abstracted_goal: str, transformation_lemmas: set[str], transformations: list[dict]) -> tuple[int, list[str], list[str]]:
    """Return a query-source score, reasons, and matched transformations."""
    score = 0
    reasons: list[str] = []
    matched_transformations: list[str] = []
    stripped_query = (query or '').strip()
    if stripped_query in {f'|- {exact_goal}', f'⊢ {exact_goal}', exact_goal}:
        score += 18
        reasons.append('returned by exact-goal query')
    elif stripped_query in {f'|- {abstracted_goal}', f'⊢ {abstracted_goal}', abstracted_goal}:
        score += 14
        reasons.append('returned by abstracted-goal query')
    query_without_quotes = stripped_query.strip('"')
    if query_without_quotes in transformation_lemmas:
        score += 18
        reasons.append('returned by explicit transformation-lemma query')
    for transformation in transformations:
        transformation_name = transformation.get('name', 'unnamed transformation')
        transformation_queries = {str(q).strip() for q in transformation.get('queries', []) if q}
        transformation_lemma_queries = set()
        for lemma in transformation.get('lemmas', []):
            lemma = _normalise_lemma_name(lemma)
            if lemma:
                transformation_lemma_queries.add(lemma)
                transformation_lemma_queries.add(f'''"{lemma.split('.')[-1]}"''')
        if stripped_query in transformation_queries or stripped_query in transformation_lemma_queries:
            if transformation_name not in matched_transformations:
                matched_transformations.append(transformation_name)
    if matched_transformations:
        score += min(10, 4 * len(matched_transformations))
        reasons.append('returned by a query associated with an inferred transformation')
    if stripped_query.startswith('"') and stripped_query.endswith('"'):
        short_query = stripped_query[1:-1].lower()
        if short_query in {'ofnat', 'tonat', 'fdiv', 'div', 'sub'}:
            score -= 4
            reasons.append('broad name-only query')
    return (score, reasons, matched_transformations)

def _domain_relevance(name: str, type_text: str, module: str, abstracted_goal: str, transformations: list[dict]) -> tuple[int, list[str]]:
    """Score domain fit; exact Int/Nat domains beat unrelated lookalikes."""
    score = 0
    reasons: list[str] = []
    name_lower = name.lower()
    type_lower = type_text.lower()
    module_lower = module.lower()
    goal_lower = abstracted_goal.lower()
    transformation_names = {t.get('name', '') for t in transformations}
    if 'fdiv' in goal_lower:
        if name_lower == 'int.ofnat_fdiv':
            score += 30
            reasons.append("exact Int.ofNat_fdiv bridge for the goal's fdiv")
        elif name_lower.startswith('int.') and ('fdiv' in name_lower or '.fdiv' in type_lower):
            score += 18
            reasons.append('declaration belongs to the Int.fdiv domain')
        if 'Nat.div normalization' in transformation_names and (name_lower.startswith('nat.') and 'div' in name_lower or 'nat.div' in type_lower or ' / ' in type_lower):
            score += 18
            reasons.append('declaration belongs to the Nat.div domain')
        if 'ediv' in name_lower or '.ediv' in type_lower:
            score -= 30
            reasons.append("uses ediv rather than the goal's fdiv")
        if 'tdiv' in name_lower or '.tdiv' in type_lower:
            score -= 30
            reasons.append("uses tdiv rather than the goal's fdiv")
        if name_lower in {'div_lt_self', 'div_le_self'} and 'Nat.div normalization' in transformation_names:
            score -= 35
            reasons.append('unqualified generic field-division theorem; prefer Nat.div theorem')
    if 'tonat' in goal_lower:
        if name_lower.startswith('int.') or 'data.int' in module_lower:
            if 'tonat' in name_lower or 'tonat' in type_lower:
                score += 18
                reasons.append('declaration belongs to the Int.toNat domain')
        elif name_lower.startswith(('cardinal.', 'enat.')) or 'cardinal' in module_lower or 'enat' in module_lower:
            score -= 55
            reasons.append('uses Cardinal/ENat.toNat, unrelated to Int.toNat')
    if 'int.ofnat' in goal_lower and name_lower.startswith('int.') and ('ofnat' in name_lower):
        score += 8
        reasons.append('name matches the Int.ofNat cast domain')
    if '-' in abstracted_goal and 'sub' in name_lower + ' ' + type_lower:
        score += 5
        reasons.append('addresses subtraction')
    if any((token in name_lower or token in type_lower or token in module_lower for token in ('bitvec', 'uint8', 'uint16', 'uint32', 'uint64', 'char.ofnat'))):
        score -= 50
        reasons.append('belongs to an unrelated numeric/character domain')
    if 'fdiv' in goal_lower and 'unbundled.basic' in module_lower and ('div' in name_lower):
        score -= 20
        reasons.append('generic abstract division theorem; weaker domain match')
    return (score, reasons)

def _proof_plan_lemma_map(proof_plan: list[dict] | None) -> dict[str, dict]:
    mapping = {}
    for step in proof_plan or []:
        lemma = _normalise_lemma_name(step.get('lemma', ''))
        if lemma and lemma not in mapping:
            mapping[lemma] = step
    return mapping

def _is_obviously_wrong_domain(name: str, module: str, goal: str) -> tuple[bool, str]:
    """Reject declarations from unrelated domains or absent goal operations."""
    name_lower = (name or '').lower()
    module_lower = (module or '').lower()
    goal_lower = (goal or '').lower()
    combined = f'{name_lower} {module_lower}'
    wrong_domain_markers = ('bitvec.', 'uint8.', 'uint16.', 'uint32.', 'uint64.', 'usize.', 'cardinal.', 'enat.',
                            'nnrat.', 'real.', 'rat.', 'floorsemiring.', 'char.ofnat')
    for marker in wrong_domain_markers:
        if marker in combined:
            return (True, f"unrelated domain marker: {marker.rstrip('.')}")
    if 'mathlib.meta.normnum' in module_lower and ('int.ofnat' in goal_lower or 'fdiv' in goal_lower):
        return (True, 'generic NormNum implementation detail, not an Int/Nat bridge')
    if 'fdiv' not in goal_lower and 'fdiv' in combined:
        return (True, 'declaration concerns fdiv, but the current goal has no fdiv')
    if 'tonat' not in goal_lower and 'tonat' in combined:
        return (True, 'declaration concerns Int.toNat, but the current goal has no toNat')
    if '-' not in goal_lower and ('nat.sub_lt' in name_lower or 'int.tonat_sub' in name_lower):
        return (True, 'declaration concerns subtraction, but the current goal has no subtraction')
    if '-' not in goal_lower and 'nat.sub' in name_lower:
        return (True, 'Nat subtraction theorem is unrelated to this goal')
    if name_lower in {'int.ofnat_lt', 'int.ofnat_le', 'int.ofnat_inj'}:
        if 'fdiv' in goal_lower or 'tonat' in goal_lower:
            return (True, 'cast-relation theorem is not the bridge for this fdiv/toNat goal')
        if goal_lower.count('int.ofnat') < 2:
            return (True, 'cast-relation theorem requires two Nat casts')
    if name_lower in {'int.tonat_natcast', 'int.tonat_natcast_add_one'}:
        if _has_toNat_subtraction(goal):
            return (True, 'direct toNat-cast theorem does not match a toNat subtraction goal')
        if name_lower.endswith('natcast_add_one') and (not _has_outer_toNat_plus_one(goal)):
            return (True, 'toNat cast-plus-one theorem does not match this expression')
        if name_lower == 'int.tonat_natcast' and _has_outer_toNat_plus_one(goal):
            return (True, 'plain toNat cast theorem is weaker than the cast-plus-one bridge')
    if name_lower == 'int.natcast_add_one' and (not (_has_toNat_subtraction(goal) and _has_fdiv_plus_one(goal))):
        return (True, 'Nat-cast addition bridge is only needed for the right-branch subtrahend')
    if name_lower == 'nat.zero_lt_succ' and (not _has_outer_toNat_plus_one(goal)):
        return (True, "successor positivity is not the current goal's final transformation")
    if name_lower == 'nat.div_lt_self' and (_has_toNat_subtraction(goal) or _has_outer_toNat_plus_one(goal)):
        return (True, 'Nat.div_lt_self is not needed for subtraction or successor positivity')
    return (False, '')

def rank_loogle_results(results: list[dict], goal: str, abstracted_goal: str, transformations: list[dict],
                        proof_plan: list[dict] | None = None) -> list[dict]:
    """Rank declarations, preferring exact proof-plan lemmas in dependency order."""
    lemma_map = _transformation_lemma_map(transformations)
    transformation_lemmas = set(lemma_map)
    plan_map = _proof_plan_lemma_map(proof_plan)
    relation = detect_main_relation(abstracted_goal)
    ranked_by_key: dict[tuple[str, str], dict] = {}
    for raw_result in results:
        name = _normalise_lemma_name(raw_result.get('name', ''))
        type_text = raw_result.get('type', '') or ''
        module = raw_result.get('module', '') or ''
        query = (raw_result.get('query', '') or '').strip()
        if not name:
            continue
        key = (name, type_text)
        entry = ranked_by_key.get(key)
        if entry is None:
            entry = {'name': name, 'type': type_text, 'module': module, 'query': query, 'queries': [], 'score': 0,
                     '_best_query_score': -10000, '_reasons': [], '_matched_transformations': [],
                     '_query_scores': []}
            ranked_by_key[key] = entry
        if query and query not in entry['queries']:
            entry['queries'].append(query)
        query_score, query_reasons, query_transforms = _query_relevance(query, goal, abstracted_goal,
                                                                        transformation_lemmas, transformations)
        entry['_query_scores'].append(query_score)
        if query_score > entry['_best_query_score']:
            entry['_best_query_score'] = query_score
            entry['query'] = query
        for reason in query_reasons:
            if reason not in entry['_reasons']:
                entry['_reasons'].append(reason)
        for transformation_name in query_transforms:
            if transformation_name not in entry['_matched_transformations']:
                entry['_matched_transformations'].append(transformation_name)
    ranked = []
    relation_markers = {'lt': (' < ',), 'le': (' ≤ ',), 'gt': (' > ',), 'ge': (' ≥ ',), 'eq': (' = ',),
                        'ne': (' ≠ ',)}
    for entry in ranked_by_key.values():
        name = entry['name']
        type_text = entry['type']
        module = entry['module']
        conclusion = _extract_type_conclusion(type_text)
        conclusion_padded = f' {conclusion} '
        score = max(entry['_query_scores'], default=0)
        reasons = list(entry['_reasons'])
        matched_transformations = list(entry['_matched_transformations'])
        exact_transformations = lemma_map.get(name, [])

        if exact_transformations:
            score += 70
            reasons.append('exact declaration name recommended by an inferred transformation')
            for transformation_name in exact_transformations:
                if transformation_name not in matched_transformations:
                    matched_transformations.append(transformation_name)
        plan_step = plan_map.get(name)
        plan_order = None
        if plan_step:
            plan_order = plan_step.get('order')
            score += 120
            reasons.append(f"exact proof-plan step {plan_order}: {plan_step.get('id')}")
        actual_namespace = name.rsplit('.', 1)[0] if '.' in name else ''
        actual_leaf = name.rsplit('.', 1)[-1].lower()
        namespace_mismatches = []
        namespace_matches = []
        for lemma in transformation_lemmas:
            expected_leaf = lemma.rsplit('.', 1)[-1].lower()
            expected_namespace = lemma.rsplit('.', 1)[0] if '.' in lemma else ''
            if expected_leaf != actual_leaf or name == lemma:
                continue
            if expected_namespace and actual_namespace == expected_namespace:
                namespace_matches.append(lemma)
            elif expected_namespace:
                namespace_mismatches.append(lemma)
        if namespace_matches and (not exact_transformations):
            score += 18
            reasons.append('matches a suggested lemma in the same namespace')
        if namespace_mismatches and (not exact_transformations):
            score -= 35
            reasons.append('same short name as a suggested lemma, but wrong namespace')
        proposition_like = _is_proposition_like(type_text)
        if proposition_like:
            score += 20
            reasons.append('declaration conclusion is proposition-like')
        else:
            score -= 55
            reasons.append('declaration appears to be a definition/type, not a theorem')
        expected_markers = relation_markers.get(relation, ())
        if expected_markers and any((marker in conclusion_padded for marker in expected_markers)):
            score += 12
            reasons.append(f"conclusion contains the goal's {relation} relation")
        domain_score, domain_reasons = _domain_relevance(name, type_text, module, abstracted_goal, transformations)
        score += domain_score
        reasons.extend(domain_reasons)
        wrong_domain, wrong_domain_reason = _is_obviously_wrong_domain(name, module, abstracted_goal)
        if wrong_domain and (not plan_step):
            score -= 200
            reasons.append(wrong_domain_reason)
        coverage_bonus = min(4, max(0, len(entry['queries']) - 1))
        if coverage_bonus:
            score += coverage_bonus
            reasons.append(f"returned by {len(entry['queries'])} distinct Loogle queries")
        entry['score'] = score
        entry['reasons'] = list(dict.fromkeys(reasons))
        entry['matched_transformations'] = matched_transformations
        entry['query_count'] = len(entry['queries'])
        entry['proposition_like'] = proposition_like
        entry['conclusion'] = conclusion
        entry['domain_compatible'] = not wrong_domain or bool(plan_step)
        entry['proof_plan_order'] = plan_order
        if plan_step:
            entry['proof_plan_step'] = dict(plan_step)
        for internal_key in ('_best_query_score', '_reasons', '_matched_transformations', '_query_scores'):
            entry.pop(internal_key, None)
        ranked.append(entry)
    ranked.sort(key=lambda item: (0 if item.get('proof_plan_order') is not None else 1,
                                  item.get('proof_plan_order') if item.get(
                                      'proof_plan_order') is not None else 10000, -item.get('score', 0),
                                  item.get('name', '').lower(), item.get('module', '').lower()))
    for index, item in enumerate(ranked, start=1):
        item['rank'] = index
    return ranked

def select_loogle_candidates(
        ranked_results: list[dict],
        transformations: list[dict],
        limit: int = LOOGLE_MAX_LLM_CANDIDATES,
        proof_plan: list[dict] | None = None
) -> list[dict]:
    """Select proof-plan lemmas first and avoid padding a complete plan.

    Behaviour:
    1. If every planned lemma is retrieved as a suitable theorem, return only
       those lemmas in dependency order.
    2. If one or more planned lemmas are missing, fill the remaining slots with
       exact transformation lemmas, then high-scoring related theorem candidates.
    3. If there is no proof plan, use the transformation and relevance fallbacks.
    """
    if limit <= 0:
        return []

    # Keep the best-ranked result for each exact declaration name.
    by_name: dict[str, dict] = {}
    for result in ranked_results:
        name = _normalise_lemma_name(result.get('name', ''))
        if name and name not in by_name:
            by_name[name] = result

    selected: list[dict] = []
    seen_names: set[str] = set()
    missing_plan_steps: list[dict] = []
    unique_plan_steps: list[dict] = []
    seen_plan_names: set[str] = set()

    # STEP 1 — select exact proof-plan declarations in dependency order.
    for step in proof_plan or []:
        name = _normalise_lemma_name(step.get('lemma', ''))
        if not name or name in seen_plan_names:
            continue
        seen_plan_names.add(name)
        unique_plan_steps.append(step)

        result = by_name.get(name)
        if (
                result is None
                or not result.get('proposition_like', False)
                or not result.get('domain_compatible', True)
        ):
            missing_plan_steps.append(dict(step))
            continue

        candidate = dict(result)
        candidate['candidate_role'] = (
            f"proof-plan step {step.get('order')}: {step.get('id')} "
            f"({step.get('direction')} rewrite/action)"
        )
        candidate['proof_plan_step'] = dict(step)
        selected.append(candidate)
        seen_names.add(name)

    # If the complete plan was retrieved, do NOT pad it with unrelated results.
    plan_is_complete = bool(unique_plan_steps) and not missing_plan_steps
    if plan_is_complete:
        return selected[:limit]

    # STEP 2 — if the plan is incomplete (or absent), add exact transformation
    # declarations that were retrieved but were not already selected.
    transformation_lemmas = _transformation_lemma_map(transformations)
    for result in ranked_results:
        name = _normalise_lemma_name(result.get('name', ''))
        if not name or name in seen_names:
            continue
        if name not in transformation_lemmas:
            continue
        if not result.get('proposition_like', False):
            continue
        if not result.get('domain_compatible', True):
            continue

        candidate = dict(result)
        candidate['candidate_role'] = 'exact inferred-transformation declaration'
        candidate['matched_transformations'] = transformation_lemmas[name]
        selected.append(candidate)
        seen_names.add(name)
        if len(selected) >= limit:
            return selected[:limit]

    # STEP 3 — only use general related theorems to fill genuine gaps.
    # This fallback MUST be outside the STEP 2 loop. If no exact
    # transformation matches, we still need to reach the fallback and
    # return a list (possibly empty), never None.
    for result in ranked_results:
        name = _normalise_lemma_name(result.get('name', ''))
        if not name or name in seen_names:
            continue
        if not result.get('proposition_like', False):
            continue
        if not result.get('domain_compatible', True):
            continue
        if result.get('score', 0) < 35:
            continue

        candidate = dict(result)
        candidate['candidate_role'] = 'related theorem candidate (fallback for incomplete plan)'
        selected.append(candidate)
        seen_names.add(name)
        if len(selected) >= limit:
            break

    return selected[:limit]

def get_missing_plan_steps(proof_plan: list[dict] | None, selected_results: list[dict]) -> list[dict]:
    """Return proof-plan steps whose exact declarations were not selected."""
    selected_names = {
        _normalise_lemma_name(item.get('name', ''))
        for item in (selected_results or [])
    }
    missing = []
    seen = set()
    for step in proof_plan or []:
        name = _normalise_lemma_name(step.get('lemma', ''))
        if name and name not in selected_names and name not in seen:
            missing.append(dict(step))
            seen.add(name)
    return missing

def search_goal(goal: str, max_results_per_query: int = LOOGLE_MAX_RESULTS_PER_QUERY,
                max_queries: int | None = None) -> dict:
    """Search Loogle for one goal.

    `max_queries` is optional and is mainly useful for bounded diagnostic runs.
    Existing pipeline calls remain unchanged when it is omitted.
    """
    abstracted = abstract_goal(goal)
    generated_queries, transformations = build_loogle_queries(goal, abstracted)
    proof_plan = build_proof_transformation_plan(abstracted)
    if max_queries is None:
        queries = generated_queries
    else:
        queries = generated_queries[:max(0, max_queries)]
    all_results = []
    for query in queries:
        results = search_mathlib(query, max_results=max_results_per_query)
        for result in results:
            all_results.append({'query': query, 'name': result.get('name', ''), 'type': result.get('type', ''),
                                'module': result.get('module', '')})
    ranked_results = rank_loogle_results(results=all_results, goal=goal, abstracted_goal=abstracted,
                                         transformations=transformations, proof_plan=proof_plan)
    selected_results = select_loogle_candidates(
        ranked_results,
        transformations,
        limit=LOOGLE_MAX_LLM_CANDIDATES,
        proof_plan=proof_plan
    ) or []
    missing_plan_steps = get_missing_plan_steps(proof_plan, selected_results)
    return {
        'goal': goal,
        'abstracted_goal': abstracted,
        'queries': queries,
        'generated_query_count': len(generated_queries),
        'searched_query_count': len(queries),
        'transformations': transformations,
        'proof_plan': proof_plan,
        'missing_plan_steps': missing_plan_steps,
        'plan_complete': bool(proof_plan) and not missing_plan_steps,
        'results': ranked_results,
        'selected_results': selected_results
    }

def get_loogle_suggestions(tactic_states: list[tuple[int, str]]) -> list[dict]:
    """Search each goal from each tactic state, caching duplicate goal searches."""
    suggestions = []
    cache: dict[str, dict] = {}
    for line_number, state in tactic_states:
        goals = extract_goals_from_state(state)
        for goal_index, goal in enumerate(goals, start=1):
            if goal not in cache:
                cache[goal] = search_goal(goal)
            search_result = cache[goal]
            suggestions.append({
                'line': line_number,
                'goal_number': goal_index,
                'goal': search_result['goal'],
                'abstracted_goal': search_result['abstracted_goal'],
                'queries': search_result['queries'],
                'transformations': search_result['transformations'],
                'proof_plan': search_result.get('proof_plan', []),
                'missing_plan_steps': search_result.get('missing_plan_steps', []),
                'plan_complete': search_result.get('plan_complete', False),
                'results': search_result['results'],
                'selected_results': search_result['selected_results']
            })
    return suggestions

def format_loogle_suggestions(loogle_suggestions: list[dict], max_candidates: int = LOOGLE_MAX_LLM_CANDIDATES,
                              include_debug: bool = False,
                              failed_rewrites: set[str] | None = None) -> str:
    """Format Loogle evidence and its ordered transformation plan for the LLM."""
    if not loogle_suggestions:
        return 'No Loogle candidates were retrieved for the current tactic states.'
    failed_rewrites = set(failed_rewrites or ())
    # Theorem retrieval is retained. Only a compiler-refuted *tactic form* is
    # suppressed; the lemma remains visible with its original type signature.
    blocked_lemmas = set()
    for tactic in failed_rewrites:
        if tactic.startswith(('rw [', 'rewrite [')):
            blocked_lemmas.add(tactic.split('[', 1)[1].strip(' ]←'))

    output = ['LOOGLE DECLARATION CANDIDATES AND ORDERED PROOF PLAN',
              'The declaration names and signatures below were returned by Loogle.',
              'A returned declaration is a candidate, not proof that it applies.',
              'Plans are heuristic; a previously rejected direct rewrite MUST NOT be repeated.',
              'Use only exact declaration names shown below. Verify each signature and side condition.']
    for suggestion in loogle_suggestions:
        output.extend(['', '=' * 72, f"ERROR LINE: {suggestion.get('line', '?')}",
                       f"GOAL {suggestion.get('goal_number', '?')}:", suggestion.get('goal', ''),
                       'ABSTRACTED GOAL:', '|- ' + suggestion.get('abstracted_goal', '')])
        proof_plan = suggestion.get('proof_plan', [])
        output.append('ORDERED PROOF-TRANSFORMATION PLAN:')
        if not proof_plan:
            output.append('No specific transformation plan inferred.')
        else:
            for step in proof_plan:
                output.append(f"{step.get('order')}. {step.get('id')} — {step.get('lemma')}")
                output.append(f"   action: {step.get('action')}; direction: {step.get('direction')}")
                suggested = step.get('suggested_tactic', '')
                if suggested in failed_rewrites:
                    output.append('   DIRECT TACTIC FORM SUPPRESSED: Lean already rejected this exact rewrite.')
                    output.append('   Alternate use: instantiate the listed theorem explicitly to construct')
                    output.append('   a typed local equality, or choose a different normalization tactic.')
                else:
                    output.append(f"   suggested tactic form: {suggested}")
                output.append(f"   before: {step.get('expected_before')}")
                output.append(f"   after: {step.get('expected_after')}")
                if step.get('depends_on'):
                    output.append('   depends on: ' + ', '.join(step['depends_on']))
                if step.get('requires'):
                    output.append('   required side conditions: ' + '; '.join(step['requires']))
                if step.get('rationale'):
                    if suggested in failed_rewrites:
                        output.append('   rationale: This theorem is relevant as a typed equality, '
                                      'but direct rewriting with it failed in Lean. '
                                      'Do not repeat that tactic form.')
                    else:
                        output.append('   rationale: ' + step['rationale'])
        missing_steps = suggestion.get('missing_plan_steps', [])
        if missing_steps:
            output.append('PLAN DECLARATIONS NOT VERIFIED BY LOOGLE:')
            output.append('Do not treat these names as retrieved or verified declarations.')
            for step in missing_steps:
                output.append(
                    f"- {step.get('lemma', '?')} "
                    f"(plan step {step.get('order', '?')}: {step.get('id', '?')})"
                )
        elif proof_plan:
            output.append('PLAN COVERAGE: every planned declaration was retrieved and selected.')
        transformations = suggestion.get('transformations', [])
        if transformations:
            output.append('INFERRED TRANSFORMATION FAMILIES:')
            for transformation in transformations:
                description = transformation.get('description', '')
                if any(lemma in description for lemma in blocked_lemmas):
                    description = ('The related theorem is still valid, but its direct rewrite '
                                   'has failed compiler matching; prefer explicit instantiation '
                                   'and a typed local equality instead.')
                output.append(f"- {transformation.get('name')}: {description}")
        selected = suggestion.get('selected_results')
        if selected is None:
            selected = suggestion.get('results', [])
        selected = selected[:max_candidates]
        output.append('RETRIEVED DECLARATIONS (exact Loogle signatures):')
        if not selected:
            output.append('No suitable theorem-like declarations were selected.')
        else:
            for index, result in enumerate(selected, start=1):
                output.append(
                    f"{index}. {result.get('name', '')} [score={result.get('score', '?')}; {result.get('candidate_role', 'related theorem candidate')}]")
                output.append(f"   type: {result.get('type', '')}")
                if result.get('module'):
                    output.append(f"   module: {result.get('module')}")
                if result.get('proof_plan_step'):
                    step = result['proof_plan_step']
                    suggested = step.get('suggested_tactic', '')
                    if suggested in failed_rewrites:
                        output.append('   plan instruction: SUPPRESSED (this direct rewrite failed in Lean)')
                    else:
                        output.append(
                            f"   plan instruction: {suggested} ({step.get('direction')})")
                if result.get('reasons'):
                    output.append('   ranking evidence: ' + '; '.join(result['reasons'][:4]))
        if include_debug:
            output.append('GENERATED LOOGLE QUERIES:')
            output.extend((f'- {query}' for query in suggestion.get('queries', [])))
            all_results = suggestion.get('results', [])
            output.append(f'FULL RANKED RESULT COUNT: {len(all_results)}')
            output.append('TOP FULL RESULTS:')
            for result in all_results[:20]:
                output.append(
                    f"- {result.get('name', '')} [score={result.get('score', 0)}]: {result.get('type', '')}")
    return '\n'.join(output)

TEST_LIVE_QUERY_LIMIT = 12
TEST_MAX_RESULTS_PER_QUERY = 8
TEST_GOALS = [('NONNEGATIVITY', '0 ≤ Int.ofNat arr.length'),
              ('FDIV LESS THAN LENGTH', '(Int.ofNat arr.length).fdiv 2 < Int.ofNat arr.length'),
              ('RIGHT RECURSIVE CALL', '(↑arr.length - ((↑arr.length).fdiv 2 + 1)).toNat < arr.length'),
              ('LEFT RECURSIVE CALL', '((Int.ofNat arr.length).fdiv 2).toNat < arr.length'),
              ('POSITIVE TO NAT MID PLUS ONE', '0 < Int.toNat ((Int.ofNat arr.length).fdiv 2 + 1)')]

def run_standalone_tests() -> None:
    """Run bounded live Loogle searches and print the full diagnostic evidence."""
    print('#' * 78)
    print('LOOGLE SEARCH GENERATOR — TRANSFORMATION-AWARE TEST')
    print(f'Maximum live queries per goal: {TEST_LIVE_QUERY_LIMIT}')
    print('#' * 78)
    for test_name, goal in TEST_GOALS:
        print('\n' + '=' * 78)
        print(f'TEST: {test_name}')
        print('=' * 78)
        print('ORIGINAL GOAL:')
        print(goal)
        abstracted = abstract_goal(goal)
        print('\nABSTRACTED GOAL:')
        print(abstracted)
        proof_plan = build_proof_transformation_plan(abstracted)
        print('\nORDERED PROOF-TRANSFORMATION PLAN:')
        if not proof_plan:
            print('None')
        else:
            for step in proof_plan:
                print(f"{step['order']}. {step['id']} | {step['lemma']} | direction={step['direction']}")
                print(f"   tactic: {step['suggested_tactic']}")
                print(f"   before: {step['expected_before']}")
                print(f"   after:  {step['expected_after']}")
                if step.get('depends_on'):
                    print('   depends on: ' + ', '.join(step['depends_on']))
                if step.get('requires'):
                    print('   requires: ' + '; '.join(step['requires']))
        queries, transformations = build_loogle_queries(goal, abstracted)
        print('\nINFERRED TRANSFORMATION FAMILIES:')
        if transformations:
            for transformation in transformations:
                print(f"- {transformation.get('name')}")
                print(f"  lemmas: {', '.join(transformation.get('lemmas', [])) or 'None'}")
        else:
            print('None')
        print(f'\nGENERATED QUERY PLAN ({len(queries)} queries):')
        for index, query in enumerate(queries, start=1):
            marker = ' [LIVE]' if index <= TEST_LIVE_QUERY_LIMIT else ''
            print(f'{index:02d}. {query}{marker}')
        print('\nRUNNING LIVE LOOGLE SEARCH...')
        result = search_goal(goal, max_results_per_query=TEST_MAX_RESULTS_PER_QUERY,
                             max_queries=TEST_LIVE_QUERY_LIMIT)
        print(
            f"Searched {result['searched_query_count']} of {result['generated_query_count']} generated queries.")
        if result.get('proof_plan'):
            if result.get('plan_complete'):
                print('PROOF PLAN COVERAGE: COMPLETE — all planned declarations were retrieved.')
            else:
                print('PROOF PLAN COVERAGE: INCOMPLETE')
                for step in result.get('missing_plan_steps', []):
                    print(f"  MISSING: {step.get('lemma')} (step {step.get('order')}: {step.get('id')})")
        print('\nACTUAL EXECUTED QUERIES:')
        for index, query in enumerate(result['queries'], start=1):
            print(f'{index:02d}. {query}')
        print('\nTOP RANKED RESULTS:')
        if result['results']:
            for index, candidate in enumerate(result['results'][:15], start=1):
                plan_order = candidate.get('proof_plan_order')
                plan_label = f'plan step {plan_order}' if plan_order is not None else 'extra'
                print(f"{index}. {candidate.get('name', '')} [score={candidate.get('score', 0)}; {plan_label}]")
                print(f"   type: {candidate.get('type', '')}")
                print(f"   module: {candidate.get('module', '')}")
                print(f"   found by: {', '.join(candidate.get('queries', []))}")
                print(f"   reasons: {'; '.join(candidate.get('reasons', [])[:5])}")
        else:
            print('No declarations returned by the searched queries.')
        print('\nSELECTED CANDIDATES FOR LLM (DEPENDENCY ORDER):')
        if result['selected_results']:
            for index, candidate in enumerate(result['selected_results'], start=1):
                print(f"{index}. {candidate.get('name', '')}")
                print(f"   type: {candidate.get('type', '')}")
                print(f"   module: {candidate.get('module', '')}")
                print(f"   role: {candidate.get('candidate_role', '')}")
        else:
            print('None')
    print('\n' + '#' * 78)
    print('TESTS FINISHED')
    print('#' * 78)

if __name__ == '__main__':
    run_standalone_tests()
