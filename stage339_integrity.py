"""Stage 3.3.9: strict branch-header integrity for bounded Lean repairs.

This module edits only an existing bounded source region. It does not invent
proof tactics, alter theorem statements, or certify a branch. Every candidate
must be checked as a complete theorem by Lean.
"""
from __future__ import annotations

import re
from hashlib import sha256

from stage31_localized_repair import (
    Site, extract_fragment, FORBIDDEN, DECLARATION,
    apply_fragment as _legacy_apply,
)
from stage331_localized_repair import apply_structural_fragment as _legacy_structural_apply

_BULLET_HEADER = re.compile(r'^(?P<indent>[ \t]*)·[ \t]*(?P<body>.+?=>)[ \t]*$')
_CASE_HEADER = re.compile(r'^(?P<indent>[ \t]*)\|[ \t]*(?P<body>.+?=>)[ \t]*$')
_BULLET_TACTIC = re.compile(r'^(?P<indent>[ \t]*)·(?P<gap>[ \t]*)(?P<body>.*)$')
_ANY_BRANCH = re.compile(r'^(?:[ \t]*·(?:[ \t]|$)|[ \t]*\|[ \t]*.+?=>[ \t]*$)')
_COMMENT_OR_COMMAND = re.compile(r'^(?:--|/-|#)')


def _leading(line: str) -> str:
    return line[:len(line) - len(line.lstrip(' \t'))]


def _indent_width(line: str) -> int:
    return len(_leading(line).expandtabs(4))


def _shift_left_columns(line: str, columns: int) -> str:
    """Remove a visual indentation offset without changing non-whitespace text."""
    prefix = _leading(line).expandtabs(4)
    body = line[len(_leading(line)):]
    return prefix[min(columns, len(prefix)):] + body


def _dedent_relative(lines: list[str]) -> list[str]:
    """Remove only the fragment's common indentation; retain all relative levels."""
    prefixes = [_leading(line).expandtabs(4) for line in lines if line.strip()]
    common = min((len(p) for p in prefixes), default=0)
    result: list[str] = []
    for line in lines:
        if not line.strip():
            result.append('')
            continue
        prefix = _leading(line).expandtabs(4)
        body = line[len(_leading(line)):]
        result.append(prefix[common:] + body)
    return result


def _protected_region(proof: str, site: Site):
    lines = proof.rstrip().splitlines()
    if site.kind not in {'branch', 'tactic_line'} or site.start < 1 or site.stop > len(lines):
        return None, 'Not a bounded branch/tactic-line site'
    if site.kind == 'tactic_line' and site.stop != site.start + 1:
        return None, 'A tactic-line bullet expansion must replace exactly one source line'
    if '\n'.join(lines[site.start:site.stop]) != site.original:
        return None, 'Proof changed since branch selection'
    before, after = lines[:site.start], lines[site.stop:]
    if sha256('\n'.join(before).encode()).hexdigest() != site.preceding_sha256:
        return None, 'Unprotected proof prefix changed'
    if sha256('\n'.join(after).encode()).hexdigest() != site.following_sha256:
        return None, 'Unprotected proof suffix changed'
    return (lines, before, after), ''


def _extract_lines(raw: str):
    fragment, reason = extract_fragment(raw)
    if fragment is None:
        return None, reason
    lines = fragment.splitlines()
    while lines and not lines[0].strip():
        lines.pop(0)
    while lines and not lines[-1].strip():
        lines.pop()
    if not lines:
        return None, 'Empty replacement fragment'
    return lines, ''


def _reject_unsafe(lines: list[str]) -> str:
    text = '\n'.join(lines)
    if FORBIDDEN.search(text) or DECLARATION.search(text):
        return 'Replacement contains a forbidden proof hole or declaration'
    if any(_COMMENT_OR_COMMAND.match(line.lstrip()) for line in lines if line.strip()):
        return 'Replacement starts a comment or command instead of a tactic'
    return ''


def _check_frozen(candidate: str, original_lines: list[str], site: Site,
                  before: list[str], after: list[str], header: str | None = None):
    new_lines = candidate.rstrip().splitlines()
    if new_lines[:site.start] != before:
        return 'Branch assembly changed frozen prefix'
    if after and new_lines[-len(after):] != after:
        return 'Branch assembly changed frozen suffix'
    if header is not None and new_lines[site.start] != header:
        return 'Original branch/case header was not preserved byte-for-byte'
    if candidate.strip() == '\n'.join(original_lines).strip():
        return 'Replacement did not change the proof'
    return ''


def _assemble_header_branch(proof: str, site: Site, raw: str):
    protected, reason = _protected_region(proof, site)
    if protected is None:
        return None, reason, False
    lines, before, after = protected
    original = site.original.splitlines()
    header = original[0]
    match = _BULLET_HEADER.match(header) or _CASE_HEADER.match(header)
    if not match:
        return None, 'Selected branch has no explicit `=>` header', False
    header_key = header.strip()
    frag_lines, reason = _extract_lines(raw)
    if frag_lines is None:
        return None, reason, False

    # A repeated header is allowed only if it is exactly the existing header.
    first = frag_lines[0]
    first_key = first.strip()
    if _BULLET_HEADER.match(first) or _CASE_HEADER.match(first):
        if first_key != header_key:
            return None, 'Opus changed the selected branch/case header', False
        frag_lines.pop(0)
    elif first.lstrip().startswith(('·', '|')):
        return None, 'Opus introduced a different branch or case header', False
    normalized = _dedent_relative(frag_lines)
    # Nested bullets/case headers are legitimate inside a selected branch
    # (for example, a nested split). A marker at the fragment's baseline would
    # be a sibling/escape and remains rejected. This is indentation validation,
    # not a claim that the nested branch is mathematically valid.
    if any(_ANY_BRANCH.match(line) and _indent_width(line) == 0
           for line in normalized):
        return None, 'Replacement contains a sibling-level branch/case header', False
    if not any(line.strip() for line in frag_lines):
        return None, 'Replacement contains no tactic body', False
    reason = _reject_unsafe(frag_lines)
    if reason:
        return None, reason, False

    header_indent = _indent_width(header)
    source_body = next((line for line in original[1:] if line.strip()), '')
    body_indent = _indent_width(source_body) if source_body else header_indent + 2
    if body_indent <= header_indent:
        body_indent = header_indent + 2
    replacement = [
        ((' ' * body_indent) + line) if line.strip() else ''
        for line in normalized
    ]
    if any(_indent_width(line) <= header_indent for line in replacement if line.strip()):
        return None, 'Replacement tactic indentation escaped its original branch', False

    candidate = '\n'.join(before + [header] + replacement + after).rstrip() + '\n'
    reason = _check_frozen(candidate, lines, site, before, after, header)
    if reason:
        return None, reason, False
    assembled = candidate.rstrip().splitlines()
    body_start = site.start + 1
    body_stop = body_start + len(replacement)
    if assembled[site.start] != header:
        return None, 'Original branch/case header changed during assembly', False
    if any(_ANY_BRANCH.match(line) and _indent_width(line) <= header_indent
           for line in assembled[body_start:body_stop]):
        return None, 'Assembled branch body escapes into a sibling branch/case', False
    return candidate, '', True


def _assemble_tactic_bullet(proof: str, site: Site, raw: str):
    """Keep the original `· ` prefix and indent all following tactics as its body.

    This handles the Stage 3.3.3 failure shape: an existing line like
    `    · simp ...` followed by sibling tactics. Opus returns tactic text only;
    the controller places the first tactic after the original bullet and aligns
    subsequent peer tactics with that first tactic, preserving deeper levels.
    """
    protected, reason = _protected_region(proof, site)
    if protected is None:
        return None, reason, False
    lines, before, after = protected
    original = site.original.splitlines()
    bullet_line = original[0]
    match = _BULLET_TACTIC.match(bullet_line)
    if not match or not match.group('body').strip():
        return None, 'Selected bullet is not a tactic-bearing bullet', False
    if _BULLET_HEADER.match(bullet_line):
        return None, 'Header branch must use header-preserving assembly', False

    bullet_prefix = match.group('indent') + '·' + match.group('gap')
    bullet_indent = len(match.group('indent').expandtabs(4))
    body_column = bullet_indent + 1 + len(match.group('gap').expandtabs(4))
    if body_column <= bullet_indent:
        return None, 'Could not establish tactic indentation after bullet', False

    frag_lines, reason = _extract_lines(raw)
    if frag_lines is None:
        return None, reason, False

    # Permit Opus to echo this bullet marker once; never permit a new sibling.
    first = frag_lines[0]
    first_stripped = first.lstrip(' \t')
    if first_stripped.startswith('·'):
        if '=>' in first_stripped:
            return None, 'Opus returned a branch header where a tactic body was required', False
        echo = _BULLET_TACTIC.match(first)
        if not echo:
            return None, 'Malformed echoed bullet marker', False
        echoed_body = echo.group('body')
        echo_offset = (len(echo.group('indent').expandtabs(4)) + 1
                       + len(echo.group('gap').expandtabs(4)))
        if echoed_body.strip():
            frag_lines[0] = echoed_body
            frag_lines[1:] = [_shift_left_columns(line, echo_offset)
                              for line in frag_lines[1:]]
        else:
            frag_lines.pop(0)
            frag_lines = [_shift_left_columns(line, echo_offset) for line in frag_lines]
    elif first_stripped.startswith('|'):
        return None, 'Opus introduced a case header into a tactic bullet', False

    if not frag_lines or not any(line.strip() for line in frag_lines):
        return None, 'Replacement contains no tactic body', False
    normalized = _dedent_relative(frag_lines)
    if any(_ANY_BRANCH.match(line) and _indent_width(line) == 0
           for line in normalized[1:]):
        return None, 'Replacement contains a sibling-level branch/case', False
    if frag_lines[0].lstrip().startswith(('·', '|')):
        return None, 'Replacement begins with a new branch/case marker', False
    reason = _reject_unsafe(frag_lines)
    if reason:
        return None, reason, False

    if not normalized or not normalized[0].strip():
        return None, 'Replacement has no first tactic', False
    # The first tactic occupies the text position immediately after the
    # preserved bullet. Its residual indentation shifts all following lines.
    first_relative = len(_leading(normalized[0]).expandtabs(4))
    following_base = body_column + first_relative
    replacement = [bullet_prefix + normalized[0]]
    for line in normalized[1:]:
        replacement.append((' ' * following_base + line) if line.strip() else '')

    # Every line after the bullet must remain strictly inside the same branch.
    for line in replacement[1:]:
        if line.strip() and _indent_width(line) <= bullet_indent:
            return None, 'Replacement tactic escaped the original bullet indentation', False

    candidate = '\n'.join(before + replacement + after).rstrip() + '\n'
    reason = _check_frozen(candidate, lines, site, before, after)
    if reason:
        return None, reason, False
    new_lines = candidate.rstrip().splitlines()
    if not new_lines[site.start].startswith(bullet_prefix):
        return None, 'Original bullet marker/prefix was not preserved', False
    if any(_ANY_BRANCH.match(line) and _indent_width(line) <= bullet_indent
           for line in new_lines[site.start + 1:site.start + len(replacement)]):
        return None, 'Replacement introduced a sibling-level branch/case marker', False
    return candidate, '', True


def _tactic_line_has_existing_body(proof: str, site: Site) -> bool:
    """A one-line bullet edit must not leave old child tactics behind."""
    lines = proof.rstrip().splitlines()
    if site.kind != 'tactic_line' or site.stop != site.start + 1:
        return False
    bullet_indent = _indent_width(lines[site.start])
    for line in lines[site.stop:]:
        if not line.strip():
            continue
        return _indent_width(line) > bullet_indent
    return False


def apply_structural_fragment(proof: str, site: Site, raw: str):
    """Assemble a bounded fragment; bool means structural assembly was applied.

    Crucially, the tactic-line path is handled too when Lean points directly at
    an existing `· tactic` line. This is the common first localized repair path;
    it must not fall back to uniform indentation when Opus returns multiple tactics.
    """
    if site.original.splitlines():
        first = site.original.splitlines()[0]
        if site.kind == 'branch' and (_BULLET_HEADER.match(first) or _CASE_HEADER.match(first)):
            return _assemble_header_branch(proof, site, raw)
        bullet = _BULLET_TACTIC.match(first)
        if (site.kind in {'branch', 'tactic_line'} and bullet
                and bullet.group('body').strip()):
            if _tactic_line_has_existing_body(proof, site):
                return None, ('A tactic-line bullet already has following child tactics; '
                              'select the complete branch instead'), False
            return _assemble_tactic_bullet(proof, site, raw)
    candidate, reason, normalized = _legacy_structural_apply(proof, site, raw)
    return candidate, reason, normalized
