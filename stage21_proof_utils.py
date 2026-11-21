"""Conservative Stage 2.1 parsing and compiler-guided cleanup.

No proof templates, lemma search or theorem-specific tactics. Every local repair
must pass the caller's safety filter and a fresh independent Lean check.
"""
from __future__ import annotations

from dataclasses import dataclass
import re


@dataclass(frozen=True)
class Repair:
    description: str
    candidate: str


_FENCE = re.compile(
    r'(?ms)^[ \t]*```(?P<language>[a-zA-Z0-9_]*)[ \t]*\n'
    r'(?P<body>.*?)^[ \t]*```[ \t]*$'
)


def extract_single_proof(response: str, *, kind: str) -> tuple[str | None, str]:
    """Extract one unambiguous complete Lean proof, otherwise reject.

    Fenced or bare output can have explanatory prose *before* the proof. Multiple
    fences/standalone proof starts are ambiguous and are always rejected.
    This only validates response structure, not proof soundness.
    """
    if kind not in {"termination", "correctness"}:
        raise ValueError(f"Invalid proof kind: {kind}")
    text = (response or "").strip()
    if not text:
        return None, "Empty Opus response; return exactly one complete Lean proof"

    fences = list(_FENCE.finditer(text))
    if '```' in text:
        if len(fences) != 1 or text.count('```') != 2:
            return None, "Multiple, incomplete or ambiguous fenced code blocks; return exactly ONE Lean proof"
        match = fences[0]
        if match.group('language').lower() not in {'', 'lean', 'lean4'}:
            return None, "Expected a Lean code block, not a different language"
        # Avoid interpreting a standalone second candidate outside the fence.
        outside = text[:match.start()] + '\n' + text[match.end():]
        if re.search(r'(?m)^\s*(?:termination_by\b|by\s*$)', outside):
            return None, "Additional proof code outside the Lean fence is ambiguous"
        candidate = match.group('body').strip()
    else:
        start_re = (r'(?m)^termination_by\b' if kind == 'termination'
                    else r'(?m)^by(?:\s*$|[ \t]+\S)')
        starts = list(re.finditer(start_re, text))
        if len(starts) != 1:
            return None, "Expected exactly one complete Lean proof beginning with " + (
                '`termination_by`' if kind == 'termination' else '`by`')
        candidate = text[starts[0].start():].strip()

    if kind == 'termination':
        if not re.match(r'^termination_by\b', candidate):
            return None, "Termination proof must start with `termination_by`"
        if len(re.findall(r'(?m)^termination_by\b', candidate)) != 1:
            return None, "Multiple termination_by clauses; return one proposal"
        if len(re.findall(r'(?m)^decreasing_by\b', candidate)) != 1:
            return None, "Exactly one `decreasing_by` clause is required"
        if re.search(r'(?m)^by\s*$', candidate):
            # A nested standalone `by` is legal under some syntax, but here it
            # is not evidence of a second top-level proposal; don't reject.
            pass
    else:
        if not re.match(r'^by(?:\s|$)', candidate):
            return None, "Correctness proof must start with `by`"
        if len(re.findall(r'(?m)^by(?:\s*$|[ \t]+\S)', candidate)) != 1:
            return None, "Multiple top-level `by` proofs; return one proposal"
        if '\n' not in candidate and re.match(r'^by[ \t]+\S', candidate):
            candidate = 'by\n  ' + candidate[3:].strip()
    return candidate, ''


_LEADING_INTRO = re.compile(
    r"^[ \t]+intro[ \t]+[A-Za-z_][A-Za-z_0-9']*(?:[ \t]+[A-Za-z_][A-Za-z_0-9']*)*[ \t]*$"
)


def propose_repairs(proof: str, errors: list[str]) -> list[Repair]:
    """Only remove a redundant FIRST intro that Lean explicitly rejected.

    Unlike a heuristic rewrite, this does not introduce any Lean proof steps.
    The caller still MUST recompile the entire theorem and verify success.
    """
    joined = '\n'.join(errors)
    if not re.search(r'(?is)introN.*?failed.*?no additional binders', joined):
        return []
    lines = proof.rstrip().splitlines()
    if len(lines) < 3 or lines[0].strip() != 'by':
        return []
    if not _LEADING_INTRO.fullmatch(lines[1]):
        return []
    if not any(line.strip() for line in lines[2:]):
        return []
    repaired = '\n'.join([lines[0]] + lines[2:]).rstrip() + '\n'
    return [Repair(
        'Removed first `intro` after Lean reported there were no binders to introduce',
        repaired,
    )]


def propose_termination_repairs(definition: str, proof: str,
                                errors: list[str]) -> list[Repair]:
    """Remove only obsolete function-and-binders syntax in termination_by.

    This is compiler-triggered syntax normalization, NOT a termination proof.
    Never infer or change the measure or the decreasing_by body. Recheck Lean.
    """
    joined = '\n'.join(errors)
    if not re.search(r"parameters bound in `termination_by`.*no longer expects the function name", joined, re.I | re.S):
        return []
    fn = re.search(r"(?m)^def\s+([A-Za-z_][A-Za-z_0-9']*)\b", definition)
    if not fn:
        return []
    lines = proof.splitlines()
    if not lines or not re.match(r'^termination_by\s+', lines[0]):
        return []
    match = re.fullmatch(
        r"termination_by[ \t]+(?P<function>[A-Za-z_][A-Za-z_0-9']*)"
        r"[ \t]+(?P<args>[A-Za-z_][A-Za-z_0-9']*(?:[ \t]+[A-Za-z_][A-Za-z_0-9']*)*)"
        r"[ \t]*=>[ \t]*(?P<measure>[^\n]+)",
        lines[0],
    )
    if not match or match.group('function') != fn.group(1):
        return []
    measure = match.group('measure').strip()
    if not measure or '=>' in measure:
        return []
    fixed = '\n'.join(['termination_by ' + measure] + lines[1:]).rstrip() + '\n'
    return [Repair('Normalized obsolete termination_by function/binder prefix for Lean 4.31', fixed)]
