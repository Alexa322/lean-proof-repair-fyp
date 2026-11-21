"""Stage 3.1: auditable, source-positioned, compiler-guided Lean tactic repair.

This module provides *editing boundaries*, not theorem-specific proof steps.
Only Opus supplies replacement proof text. The caller must check the entire
patched theorem/termination block with Lean before reporting any success.

A localized site is chosen only when an actual Lean error points to a line in
Opus's previous proof. No goals, hypotheses or source positions are invented.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from hashlib import sha256
import re
from typing import Sequence

from lean_diagnostics_stage2_1 import analyze


FENCE = re.compile(
    r'(?ms)^[ \t]*```(?P<language>[a-zA-Z0-9_]*)[ \t]*\n'
    r'(?P<body>.*?)^[ \t]*```[ \t]*$'
)
BULLET = re.compile(r'^(?P<indent>[ \t]*)·(?:[ \t]|$)')
CASE = re.compile(r'^(?P<indent>[ \t]*)\|[ \t]+[^\n]+?=>[ \t]*(.*)$')
FORBIDDEN = re.compile(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial)\b')
DECLARATION = re.compile(
    r'(?m)^\s*(?:import|theorem|lemma|def|example|instance|namespace|section|end|'
    r'set_option|attribute|open|variable|universe|opaque|constant|noncomputable)\b'
)


@dataclass(frozen=True)
class Site:
    kind: str  # tactic_line or branch
    start: int  # zero-based index into proof.splitlines()
    stop: int   # exclusive
    start_line: int  # absolute line in Lean's compiled source
    indent: str
    original: str
    error_kind: str
    error_message: str
    reported_goal: str | None
    reported_hypotheses: tuple[str, ...]
    reported_case: str | None
    preceding_sha256: str
    following_sha256: str

    def serialize(self) -> dict:
        return asdict(self)


def proof_start_line(definition: str, theorem: str) -> int:
    """Absolute Lean line of the `by` token when using test.verify layout.

    test.verify writes: `import Mathlib\\n\\n{definition}\\n\\n{theorem} := {proof}\\n`.
    Opus's initial `by` is on the same line as the theorem's `:=`.
    """
    return ('import Mathlib\n\n' + definition + '\n\n' + theorem + ' := ').count('\n') + 1


def _whitespace(s: str) -> str:
    return s[:len(s) - len(s.lstrip(' \t'))]


def _sibling_stop(lines: list[str], start: int) -> int:
    """Find end of a bullet or `| case` section, without crossing siblings."""
    first = lines[start]
    m = BULLET.match(first) or CASE.match(first)
    if not m:
        return start + 1
    level = len(m.group('indent').expandtabs(4))
    for j in range(start + 1, len(lines)):
        text = lines[j]
        if not text.strip():
            continue
        ws = len(_whitespace(text).expandtabs(4))
        if ws < level:
            return j
        if ws == level:
            return j
    return len(lines)


def _enclosing_bullet(lines: list[str], index: int) -> int | None:
    """Look upward for the nearest still-open `·` or `| case` branch."""
    current_indent = len(_whitespace(lines[index]).expandtabs(4))
    for j in range(index, 0, -1):
        if not lines[j].strip():
            continue
        indent = len(_whitespace(lines[j]).expandtabs(4))
        if j < index and indent >= current_indent:
            continue
        if BULLET.match(lines[j]) or CASE.match(lines[j]):
            if j == index or indent < current_indent:
                return j
        if j < index and indent <= current_indent:
            current_indent = indent
    return None


def select_site(proof: str, definition: str, theorem: str,
                errors: Sequence[str], *, branch_for_unsolved: bool = True,
                prefer_branch: bool = False) -> Site | None:
    """Identify a sound *edit boundary*, not a proved or invented Lean state.

    Only Lean-reported error positions inside the actual proof may be targeted.
    Prefer a failing tactic line. For `unsolved goals`, target the smallest
    enclosing proof branch if available so the model can finish that branch.
    """
    lines = proof.rstrip().splitlines()
    if len(lines) < 2 or lines[0].strip() != 'by':
        return None
    base = proof_start_line(definition.strip(), theorem.strip())
    issues = analyze(errors)['issues']
    for issue in issues:
        line_no = issue['line']
        if line_no is None:
            continue
        index = line_no - base
        if index < 1 or index >= len(lines):
            continue
        source_line = lines[index]
        if not source_line.strip() or re.match(r'^\s*(?:--|/-)', source_line):
            continue
        # Do not tamper with function definitions, theorem statements, or the `by` head.
        if prefer_branch or (branch_for_unsolved and issue['kind'] == 'unsolved_goals'):
            enclosing = _enclosing_bullet(lines, index)
            if enclosing is not None:
                start = enclosing
                stop = _sibling_stop(lines, start)
                kind = 'branch'
            else:
                start, stop, kind = index, index + 1, 'tactic_line'
        else:
            start, stop, kind = index, index + 1, 'tactic_line'
        if stop <= start or start < 1:
            continue
        # Avoid a branch that accidentally spans other sibling branches.
        if kind == 'branch' and stop - start > 35:
            continue
        before = '\n'.join(lines[:start]); after = '\n'.join(lines[stop:])
        return Site(
            kind=kind, start=start, stop=stop,
            start_line=base + start,
            indent=_whitespace(lines[start]),
            original='\n'.join(lines[start:stop]),
            error_kind=issue['kind'], error_message=issue['message'],
            reported_goal=issue['goal'],
            reported_hypotheses=tuple(issue['hypotheses']),
            reported_case=issue['case'],
            preceding_sha256=sha256(before.encode()).hexdigest(),
            following_sha256=sha256(after.encode()).hexdigest(),
        )
    return None


def extract_fragment(raw: str) -> tuple[str | None, str]:
    """Accept exactly one Lean tactic fragment (no full proof or declarations)."""
    value = (raw or '').strip()
    if not value:
        return None, 'Empty response: return one Lean tactic fragment'
    fences = list(FENCE.finditer(value))
    if '```' in value:
        if len(fences) != 1 or value.count('```') != 2:
            return None, 'Ambiguous, multiple, or unfinished code fences'
        match = fences[0]
        if match.group('language').lower() not in {'', 'lean', 'lean4'}:
            return None, 'Fragment must be Lean code'
        outside = value[:match.start()] + '\n' + value[match.end():]
        if re.search(r'(?m)^\s*(?:by\b|·(?:\s|$)|\|(?:\s|$)|termination_by\b|decreasing_by\b)', outside):
            return None, 'Extra proof candidate outside code fence'
        value = match.group('body').strip('\n')
    if len(value) > 8000 or len(value.splitlines()) > 90:
        return None, 'Localized fragment exceeds bounded repair size'
    if FORBIDDEN.search(value) or DECLARATION.search(value) or re.search(r'(?m)^\s*#', value):
        return None, 'Forbidden proof hole, declaration or command in fragment'
    if re.search(r'(?m)^\s*(?:termination_by|decreasing_by)\b', value):
        return None, 'Use only tactics here, not termination headers'
    # A root `by` is a complete-proof response, not a fragment. Nested `:= by`
    # inside a tactic is legal; it must not be confused with a root `by`.
    if re.match(r'^\s*by(?:\s|$)', value):
        return None, 'Return a tactic fragment, not a complete `by` proof'
    if not value.strip():
        return None, 'Fragment contains no tactics'
    if '\x00' in value or '\r' in value:
        return None, 'Invalid control character in fragment'
    return value, ''


def _dedent_and_indent(fragment: str, indent: str) -> list[str]:
    """Adjust formatting only; preserve all Opus-authored commands verbatim."""
    raw_lines = fragment.strip('\n').splitlines()
    nonempty = [line for line in raw_lines if line.strip()]
    common = min((len(_whitespace(line).expandtabs(4)) for line in nonempty), default=0)
    normalized = []
    for line in raw_lines:
        if not line.strip():
            normalized.append('')
        else:
            # tabs are expanded in model-supplied code to avoid mixed tab indent.
            normalized.append(indent + line.expandtabs(4)[common:])
    return normalized


def apply_fragment(proof: str, site: Site, fragment: str) -> tuple[str | None, str]:
    """Replace exactly the preselected source lines and preserve the rest."""
    lines = proof.rstrip().splitlines()
    if site.start < 1 or site.stop > len(lines):
        return None, 'Repair site is outside this proof'
    if '\n'.join(lines[site.start:site.stop]) != site.original:
        return None, 'Proof changed since the repair site was selected'
    before = '\n'.join(lines[:site.start]); after = '\n'.join(lines[site.stop:])
    if sha256(before.encode()).hexdigest() != site.preceding_sha256 or \
       sha256(after.encode()).hexdigest() != site.following_sha256:
        return None, 'Unprotected lines changed since site selection'
    candidate, problem = extract_fragment(fragment)
    if candidate is None:
        return None, problem
    replacement = _dedent_and_indent(candidate, site.indent)
    if not replacement or not replacement[0].strip():
        return None, 'Missing first tactic line'
    if site.kind == 'branch':
        old = lines[site.start].lstrip()
        new = replacement[0].lstrip()
        if old.startswith('·') and not re.match(r'^·(?:\s|$)', new):
            return None, 'Branch replacement must retain its leading `·` bullet'
        if old.startswith('|'):
            # Keep the original Lean case header exactly; Opus can edit its body.
            old_head = old.split('=>', 1)[0] + '=>'
            if not new.startswith(old_head):
                return None, 'Branch replacement must retain its exact `| ... =>` header'
    else:
        # Don't turn a tactic line into a new sibling branch or declaration.
        old = lines[site.start].lstrip()
        new = replacement[0].lstrip()
        if old.startswith('·') and not re.match(r'^·(?:\s|$)', new):
            return None, 'Bullet line must retain its leading `·`'
        if not old.startswith(('·', '|')) and new.startswith(('·', '|')):
            return None, 'A single tactic edit may not create a sibling branch'
        if old.startswith('|') and not new.startswith(old.split('=>', 1)[0] + '=>'):
            return None, 'Induction case header must remain unchanged'
    patched_lines = lines[:site.start] + replacement + lines[site.stop:]
    patched = '\n'.join(patched_lines).rstrip() + '\n'
    if patched.strip() == proof.strip():
        return None, 'Fragment did not change the proof'
    if FORBIDDEN.search(patched) or DECLARATION.search(patched):
        return None, 'Patched proof contains a forbidden construct'
    return patched, ''


def localized_prompt(definition: str, theorem: str, proof: str,
                     site: Site, errors: Sequence[str], rejection: str = '') -> str:
    """Request one replacement without giving the model a canned proof."""
    context = '\n'.join([
        f'Lean-reported case: {site.reported_case or "(none printed)"}',
        'Lean-reported hypotheses:\n' + ('\n'.join(site.reported_hypotheses) or '(none printed)'),
        'Lean-reported goal: ' + (site.reported_goal or '(no ⊢ goal printed)'),
        'Lean error: ' + site.error_message[:3000],
    ])
    return f'''Repair ONLY the marked {site.kind} of an existing Lean 4 proof.

The Python translation and correctness theorem are fixed. The preceding and
following proof lines are FROZEN and must remain unchanged. The system will
splice your replacement into the exact source location and check the WHOLE
theorem with Lean. You must invent the replacement tactics yourself. No
algorithm-specific proof recipe or prewritten proof is provided.

Return exactly ONE Lean code fragment (fenced lean block preferred), with
NO explanation, NO top-level `by`, NO theorem/def/import/termination header,
and NO sorry/admit/axiom/unsafe/partial. Your fragment REPLACES ONLY the
marked lines. Keep the same indentation-relative structure, and preserve the
leading `·` bullet or `| ... =>` case header if the marked lines begin with one.
The first fragment line will be indented to the marked line's existing level.

VERIFIED FUNCTION:
{definition}

IMMUTABLE THEOREM HEADER:
{theorem}

FULL PREVIOUS PROOF (context only — do not return it):
{proof}

SOURCE REGION TO REPLACE (absolute Lean line {site.start_line}, proof lines
{site.start + 1} to {site.stop}):
<replace>
{site.original}
</replace>

COMPILER-GROUNDED CONTEXT:
{context}

PRIOR REPAIR REJECTION (if any):
{rejection or '(none)'}
'''


def select_termination_body(proof: str, errors: Sequence[str]) -> str | None:
    """Select Opus-written decreasing_by body, keeping its measure unchanged.

    Termination goals need not point to a body line, because Lean generates
    decreasing obligations in elaboration. We can still scope the editable part
    to the explicitly present `decreasing_by` tactic body, without changing
    the measure. This is not a general proof-state query.
    """
    if not errors:
        return None
    lines = proof.rstrip().splitlines()
    positions = [i for i, line in enumerate(lines) if re.match(r'^decreasing_by\s*$', line)]
    if len(positions) != 1 or positions[0] == len(lines)-1:
        return None
    head = '\n'.join(lines[:positions[0]+1])
    if not re.match(r'^termination_by\b', head):
        return None
    return '\n'.join(lines[positions[0]+1:])


def apply_termination_body(proof: str, fragment: str) -> tuple[str | None, str]:
    old = select_termination_body(proof, ['prior Lean failure'])
    if old is None:
        return None, 'No uniquely identifiable decreasing_by tactics'
    parsed, reason = extract_fragment(fragment)
    if parsed is None:
        return None, reason
    lines = proof.rstrip().splitlines()
    pos = next(i for i, line in enumerate(lines) if line.strip() == 'decreasing_by')
    new_body = _dedent_and_indent(parsed, '  ')
    updated = '\n'.join(lines[:pos+1] + new_body).rstrip() + '\n'
    if updated.strip() == proof.strip():
        return None, 'Unchanged decreasing_by tactics'
    if FORBIDDEN.search(updated) or DECLARATION.search(updated):
        return None, 'Unsafe termination proof'
    return updated, ''


def termination_local_prompt(definition: str, proof: str,
                             errors: Sequence[str], rejection: str = '') -> str:
    from lean_diagnostics_stage2_1 import for_opus
    return f'''Repair only the tactic BODY of `decreasing_by` for this Lean 4.31
termination proof. Keep the Opus-chosen `termination_by` MEASURE and the entire
definition unchanged. Return exactly ONE code fragment containing only the
replacement `decreasing_by` tactics, NO `decreasing_by` header, NO
`termination_by`, NO theorem/declaration, NO `by` at the start, and no
sorry/admit/axiom/unsafe/partial. Do not propose alternatives or a full proof.

FIXED DEFINITION:
{definition}

OPUS-AUTHORED TERMINATION BLOCK (its header/measure is FROZEN):
{proof}

CURRENT decreasing_by BODY (replace this entire body):
{select_termination_body(proof, errors) or '(unavailable)'}

ACTUAL LEAN DIAGNOSTICS:
{for_opus(errors)}

PREVIOUS REJECTION:
{rejection or '(none)'}
'''
