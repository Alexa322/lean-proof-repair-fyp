"""Stage 3.3.4 narrowly scoped deterministic cleanup based on Lean diagnostics."""
from __future__ import annotations

import re
from stage31_localized_repair import proof_start_line
from lean_diagnostics_stage2_1 import analyze

_UNKNOWN = re.compile(
    r"(?m)^line\s+(?P<line>\d+):\d+:\s*Unknown identifier\s+[`'‘](?P<name>[A-Za-z_][A-Za-z_0-9']*)[`'’]"
)
_CLEAR = re.compile(r"^(?P<indent>[ \t]*)clear[ \t]+(?P<name>[A-Za-z_][A-Za-z_0-9']*)[ \t]*$")


def _leading(line: str) -> str:
    return line[:len(line) - len(line.lstrip(' \t'))]


def propose_redundant_clear_after_subst(proof: str, definition: str,
                                        theorem: str, errors):
    """Remove `clear x` only when Lean says x is unknown and prior line is `subst x`.

    The returned candidate is not accepted as proof: caller must safety-check and
    compile the entire theorem with Lean. The edit is limited to that one line.
    """
    lines = proof.rstrip().splitlines()
    if len(lines) < 2:
        return None
    base = proof_start_line(definition.strip(), theorem.strip())
    for error in errors or ():
        for match in _UNKNOWN.finditer(str(error)):
            index = int(match.group('line')) - base
            name = match.group('name')
            if index <= 0 or index >= len(lines):
                continue
            clear_match = _CLEAR.fullmatch(lines[index])
            if not clear_match or clear_match.group('name') != name:
                continue
            # Only whitespace/comments may intervene; require the nearest prior
            # nonblank source line to be the exact subst of the same identifier.
            previous = index - 1
            while previous >= 0 and (not lines[previous].strip()
                    or lines[previous].lstrip().startswith('--')):
                previous -= 1
            if previous < 0:
                continue
            if lines[previous].strip() != f'subst {name}':
                continue
            if _leading(lines[previous]) != clear_match.group('indent'):
                continue
            # If Lean reported an earlier error at or before `subst`, context is
            # not reliable enough for this deterministic cleanup.
            parsed = analyze(errors or ())['issues']
            if any(issue['line'] is None or issue['line'] <= base + previous
                   for issue in parsed):
                continue
            revised = lines[:index] + lines[index + 1:]
            return '\n'.join(revised).rstrip() + '\n', (
                f'Removed `clear {name}` after `subst {name}` because Lean reports '
                f'that {name} is no longer in scope; complete theorem recheck required'
            )
    return None
