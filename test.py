"""Lean4 proof repair (termination and correctness): Lean -> Loogle -> Opus -> Lean.

Keep this file alongside loogle_search.py. Set ANTHROPIC_AUTH_TOKEN and
ANTHROPIC_BASE_URL in .env, and run from the parser directory.

Termination mode locks the function body; correctness mode also locks the theorem statement.
"""

import argparse
import json
import os
import re
import subprocess
from pathlib import Path
from uuid import uuid4

from dotenv import load_dotenv
import loogle_search

load_dotenv()

LEAN_PROJECT = Path(os.getenv("LEAN_PROJECT", "/Users/nekurill/Desktop/year4/FYP/MyProject"))
MAX_ATTEMPTS = 6  # Default when pressing Run in PyCharm; CLI can override.
SIZEOF_MEASURE_STALL_THRESHOLD = 2  # Compiler-confirmed failures for one measure before switching.
LEAN_TIMEOUT = 1000
MAX_APPLY_SUGGESTIONS_PER_LINE = 3
MAX_APPLY_SUGGESTIONS_TOTAL = 10
MAX_SUGGESTION_CHARS = 8000
MAX_TACTIC_STATES_PER_LINE = 1
MAX_TACTIC_STATE_CHARS = 6000
MAX_TACTIC_STATES_TOTAL = 16000
MAX_DIAGNOSTIC_ANCHORS = 24
PRINT_FULL_PROMPT = False  # Set True only when inspecting full Opus prompts.

_opus_client = None


def run_lean(file_name: str, timeout: int | None = LEAN_TIMEOUT):
    """Use the project's pinned Lean/Mathlib environment, not a global Lean."""
    args = ["lake", "env", "lean", "--json", file_name]
    try:
        return subprocess.run(args, cwd=str(LEAN_PROJECT), capture_output=True,
                              text=True, timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        return None
    except OSError as exc:
        return subprocess.CompletedProcess(args, 127, "", f"Lean command failed: {exc}")


def lean_messages(result):
    """Lean --json prints one JSON message per line; skip non-JSON startup text."""
    for output in (result.stdout or "", result.stderr or ""):
        for line in output.splitlines():
            try:
                value = json.loads(line)
            except (json.JSONDecodeError, TypeError):
                continue
            if isinstance(value, dict):
                yield value


def verify(file_name: str, lean_func: str = "", proof: str = "",
           write_to_file: bool = True, timeout: int | None = LEAN_TIMEOUT
           ) -> tuple[bool, list[str], list[tuple[int | None, str]], list[int], list[int]]:
    """Return success, errors, suggestions, ALL error lines, unknown-name lines."""
    path = LEAN_PROJECT / file_name
    if write_to_file:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(f"import Mathlib\n\n{lean_func}\n\n{proof}\n", encoding="utf-8")
    result = run_lean(file_name, timeout)
    if result is None:
        return False, [f"Lean timed out after {timeout} seconds."], [], [], []

    errors = []
    suggestions = []
    error_lines = set()
    unknown_lines = set()
    seen_errors = set()
    for data in lean_messages(result):
        severity = data.get("severity")
        message = str(data.get("data") or "").strip()
        pos = data.get("pos") or {}
        line = pos.get("line") if isinstance(pos, dict) else None
        column = pos.get("column") if isinstance(pos, dict) else None
        kind = str(data.get("kind") or "")
        if severity == "error":
            if isinstance(line, int) and line > 0:
                error_lines.add(line)
            key = (line, column, message, kind)
            if key not in seen_errors:
                errors.append(f"line {line}:{column}: {message}")
                seen_errors.add(key)
            if (isinstance(line, int) and line > 0 and
                    ("unknownIdentifier" in kind or
                     re.search(r"unknown (?:identifier|constant)", message, re.I))):
                unknown_lines.add(line)
        elif severity in {"info", "information", "warning"}:
            if message.startswith(("Try this:", "Try these:")):
                pair = (line, message)
                if pair not in suggestions:
                    suggestions.append(pair)
            # Lean permits `sorry` with an exit code of zero. Reject it explicitly.
            if severity == "warning" and re.search(r"declaration uses ['‘]?sorry", message, re.I):
                key = (line, column, message, kind)
                if key not in seen_errors:
                    errors.append(f"line {line}:{column}: {message}")
                    seen_errors.add(key)
    if result.returncode != 0 and not errors:
        errors.append((result.stderr or result.stdout or
                       f"Lean exited with status {result.returncode}").strip())
    return (result.returncode == 0 and not errors, errors, suggestions,
            sorted(error_lines), sorted(unknown_lines))


# Only full tactic-command lines may be replaced. Do not replace `have`, `by`,
# `first`, declarations, multiline terms, or ordinary Lean expressions.
TACTIC_PATTERN = re.compile(
    # Capture both `| exact h` (first branches) and `| nil => simp` /
    # `| cons x xs ih => simp` (single-line induction-case tactics).
    r"^(?P<indent>[ \t]*)(?P<branch>(?:·|\|(?:[ \t]+[A-Za-z_][\w']*(?:[ \t]+[A-Za-z_][\w']*)*[ \t]*=>)?)[ \t]*)?"
    r"(?P<tactic>simp_all|simp_wf|simp|dsimp|apply|exact|refine|rw|rewrite|"
    r"omega|norm_num|positivity|linarith|nlinarith|aesop|assumption|"
    r"rfl|decide|tauto|norm_cast|push_cast|ring_nf|ring|change|"
    r"constructor|split|cases|rcases|obtain|intro|intros|trivial|"
    r"subst|contradiction|exfalso|first_assumption|done)\b"
)


def _proof_start(lines: list[str], mode: str = "termination") -> int | None:
    """Find the beginning of the *editable* tactics, excluding fixed declarations.

    For correctness, find the last theorem declaration and its `:= by` line,
    which may be separated from the theorem header by several lines.
    """
    if mode == "termination":
        for line_number, line in enumerate(lines, 1):
            if line.strip().startswith("decreasing_by"):
                return line_number + 1
        return None
    if mode == "correctness":
        theorem_lines = [i for i, line in enumerate(lines, 1)
                         if re.match(r"^theorem\s+", line)]
        if not theorem_lines:
            return None
        start = theorem_lines[-1]
        for line_number in range(start, len(lines) + 1):
            if ":=" in lines[line_number - 1] and re.search(r":=\s*by\b", lines[line_number - 1]):
                return line_number + 1
        return None
    raise ValueError(f"Unknown proof mode: {mode}")


def _eligible_lines(lines: list[str], mode: str = "termination") -> set[int]:
    start = _proof_start(lines, mode)
    if start is None:
        return set()
    return {i for i in range(start, len(lines) + 1)
            if TACTIC_PATTERN.match(lines[i - 1]) and
            not lines[i - 1].lstrip().startswith("--")}


def route_diagnostic_lines(source_file: Path, error_lines: list[int],
                           mode: str = "termination") -> tuple[list[int], list[int]]:
    """Map compiler errors on structural lines to nearby, runnable proof tactics.

    Structural `have` / `first` / `decreasing_by` lines cannot be replaced with
    Lean tactics. Prefer a nearby tactic AFTER a structural line (within 8
    lines); otherwise use the previous tactic. All coordinates are 1-based.
    """
    lines = source_file.read_text(encoding="utf-8").splitlines()
    eligible = _eligible_lines(lines, mode)
    if not eligible:
        return [], []
    proof_start = _proof_start(lines, mode)
    anchors = set()
    for line in sorted(set(error_lines)):
        if not isinstance(line, int) or line < proof_start or line > len(lines):
            # Lean can report an unsolved termination goal at `decreasing_by`.
            if line != proof_start - 1:
                continue
        if line in eligible:
            anchors.add(line)
            continue
        after = [n for n in range(max(line, proof_start), min(line + 8, len(lines)) + 1)
                 if n in eligible]
        before = [n for n in range(max(proof_start, line - 8), min(line, len(lines)) + 1)
                  if n in eligible]
        if after:
            anchors.add(after[0])
        elif before:
            anchors.add(before[-1])
    chosen = sorted(anchors)[:MAX_DIAGNOSTIC_ANCHORS]
    return chosen, chosen   # a selected anchor is a complete eligible tactic line


def create_diagnostic_file(source_file: Path, target_file: Path,
                           line_numbers: list[int], replacement: str,
                           mode: str = "termination") -> list[int]:
    """Replace only standalone tactics, retaining original 1-based line numbers."""
    lines = source_file.read_text(encoding="utf-8").splitlines()
    eligible = _eligible_lines(lines, mode)
    replaced = []
    for line_number in sorted(set(line_numbers)):
        if line_number not in eligible:
            continue
        match = TACTIC_PATTERN.match(lines[line_number - 1])
        if not match:
            continue
        lines[line_number - 1] = lines[line_number - 1][:match.start("tactic")] + replacement
        replaced.append(line_number)
    target_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return replaced


def create_state_diagnostic(source_file: Path, target_file: Path,
                            error_lines: list[int],
                            mode: str = "termination") -> dict[int, int]:
    """Use `trace_state; tactic` on the SAME line, safely inside `·`/`|`.

    This preserves surrounding Lean syntax, original positions, and branch
    scoping. `· trace_state; omega` / `| trace_state; exact ...` are valid
    tactic sequences; inserting a separate `trace_state` before a bullet isn't.
    """
    lines = source_file.read_text(encoding="utf-8").splitlines()
    eligible = _eligible_lines(lines, mode)
    mapped = {}
    for line_number in sorted(set(error_lines)):
        if line_number not in eligible:
            continue
        line = lines[line_number - 1]
        match = TACTIC_PATTERN.match(line)
        if match:
            lines[line_number - 1] = line[:match.start("tactic")] + "trace_state; " + line[match.start("tactic"):]
            mapped[line_number] = line_number
    target_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return mapped


def get_tactic_states(error_lines: list[int],
                      mode: str = "termination") -> list[tuple[int, str]]:
    if not error_lines:
        return []
    source = LEAN_PROJECT / "check.lean"
    target = LEAN_PROJECT / "state_check.lean"
    state_map = create_state_diagnostic(source, target, error_lines, mode=mode)
    if not state_map:
        return []
    result = run_lean(target.name)
    if result is None:
        return []
    states = []
    seen = set()
    per_line = {}
    total = 0
    for msg in lean_messages(result):
        if msg.get("severity") not in {"info", "information", "trace"}:
            continue
        state = str(msg.get("data") or "").strip()
        if "⊢" not in state:
            continue
        pos = msg.get("pos") or {}
        diagnostic_line = pos.get("line") if isinstance(pos, dict) else None
        line = state_map.get(diagnostic_line)
        if line is None or (line, state) in seen:
            continue
        seen.add((line, state))
        if per_line.get(line, 0) >= MAX_TACTIC_STATES_PER_LINE:
            continue
        remaining = MAX_TACTIC_STATES_TOTAL - total
        if remaining <= 0:
            break
        state = state[:min(MAX_TACTIC_STATE_CHARS, remaining)]
        states.append((line, state))
        per_line[line] = per_line.get(line, 0) + 1
        total += len(state)
    return states


# Errors on `have h : P := by omega` were previously routed to the NEXT
# standalone tactic. That obscured the failed intermediate claim and meant
# Loogle never saw P as a goal. Instrument only compiler-reported `have` lines.
INLINE_HAVE_OMEGA = re.compile(r"(?P<before>^\s*have\s+[^\n]*?\s*:=\s*by\s+)omega(?P<after>\s*(?:--.*)?)$")
NESTED_HAVE_OMEGA = re.compile(r"\(\s*by\s+omega\s*\)")


def _inline_have_claim(line: str) -> str | None:
    """Detect a single-line `have` containing either direct or nested omega.

    For nested omega, the failed subgoal might differ from the outer `have`
    claim; the traced Lean state is authoritative about the exact subgoal.
    """
    if not re.match(r"^\s*have\s+", line):
        return None
    if not (INLINE_HAVE_OMEGA.match(line) or NESTED_HAVE_OMEGA.search(line)):
        return None
    claim = re.search(r"^\s*have\s+[^:\n]+:\s*(.*?)\s*:=", line)
    return " ".join(claim.group(1).split()) if claim else None


def create_inline_have_diagnostic(source_file: Path, target_file: Path,
                                  error_lines: list[int],
                                  mode: str = "termination") -> dict[int, int]:
    """Add `trace_state` to *only* failed single-line have/omega assertions.

    Unlike routing to a nearby standalone tactic, this captures the actual
    proposition that the failed `have` attempted to establish. Keep line
    numbers unchanged and leave the function and theorem header untouched.
    """
    lines = source_file.read_text(encoding="utf-8").splitlines()
    proof_start = _proof_start(lines, mode)
    mapped = {}
    if proof_start is None:
        return mapped
    for number in sorted(set(error_lines)):
        if not (proof_start <= number <= len(lines)):
            continue
        line = lines[number - 1]
        if not _inline_have_claim(line):
            continue
        match = INLINE_HAVE_OMEGA.match(line)
        if match:
            lines[number - 1] = match.group("before") + "trace_state; omega" + match.group("after")
            mapped[number] = number
        elif NESTED_HAVE_OMEGA.search(line):
            lines[number - 1] = NESTED_HAVE_OMEGA.sub(
                "(by trace_state; omega)", line, count=1)
            mapped[number] = number
    if mapped:
        target_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return mapped


def get_inline_have_states(source_file: Path, error_lines: list[int],
                           mode: str = "termination") -> list[tuple[int, str]]:
    """Extract tactic states for compiler-rejected intermediate assertions."""
    target = LEAN_PROJECT / "inline_have_check.lean"
    state_map = create_inline_have_diagnostic(source_file, target, error_lines, mode)
    if not state_map:
        return []
    result = run_lean(target.name)
    if result is None:
        return []
    states = []
    seen = set()
    total = 0
    for msg in lean_messages(result):
        if msg.get("severity") not in {"info", "information", "trace"}:
            continue
        state = str(msg.get("data") or "").strip()
        if "⊢" not in state:
            continue
        pos = msg.get("pos") or {}
        line = state_map.get(pos.get("line")) if isinstance(pos, dict) else None
        if line is None or (line, state) in seen or total >= MAX_TACTIC_STATES_TOTAL:
            continue
        seen.add((line, state))
        state = state[:min(MAX_TACTIC_STATE_CHARS, MAX_TACTIC_STATES_TOTAL - total)]
        states.append((line, state))
        total += len(state)
    return states


def arithmetic_assertion_failures(lean_func: str, proof: str,
                                  errors: list[str]) -> list[tuple[str, str]]:
    """Return compiler-rejected `have` claims; do not assume they are false.

    These are evidence of *unproved* claims in the current proof context, not
    evidence that a particular theorem/measure is wrong.
    """
    source = (f"import Mathlib\n\n{lean_func}\n\n{proof}\n").splitlines()
    found = []
    for error in errors:
        match = re.match(r"line (\d+):(?:\d+|None):\s*(.*)", error, re.S)
        if match is None or "omega could not prove the goal" not in match.group(2).lower():
            continue
        number = int(match.group(1))
        if number < 1 or number > len(source):
            continue
        claim = _inline_have_claim(source[number - 1])
        if claim is not None:
            found.append((f"have:{claim}", f"line {number}: {claim}"))
    return list(dict(found).items())


def assertion_strategy_feedback(lean_func: str, proof: str,
                                errors: list[str],
                                failure_counts: dict[str, int]) -> str:
    """Focused repair hints based on actual repeatedly rejected obligations."""
    parts = []
    for signature, label in arithmetic_assertion_failures(lean_func, proof, errors):
        count = failure_counts.get(signature, 0)
        if count >= 2:
            parts.append(
                f"- {label} FAILED {count} compiler checks. Do not repeat this "
                "unsupported intermediate claim. Determine whether it follows "
                "from the branch conditions; if not, remove/replace it. "
                "If it does follow, supply the missing arithmetic or division "
                "lemma and prove the actual goal separately."
            )
        else:
            parts.append(
                f"- {label} could not be proved. This is an attempted `have`, "
                "NOT an established hypothesis. Inspect its assumptions before "
                "using it downstream."
            )
    if not parts:
        return (
            "No failed inline arithmetic assertion found. If `omega` does not "
            "close a goal involving division or casts, examine the actual "
            "tactic state and supply appropriate verified lemmas first. "
            "Do not treat a proof-tactic failure as evidence that an otherwise "
            "suitable termination measure must be replaced."
        )
    return "\n".join(parts)


def filter_apply_suggestions(suggestions: list[tuple[int | None, str]]
                             ) -> list[tuple[int | None, str]]:
    chosen = []
    counts = {}
    total_chars = 0
    for line, suggestion in suggestions:
        if counts.get(line, 0) >= MAX_APPLY_SUGGESTIONS_PER_LINE:
            continue
        remaining = MAX_SUGGESTION_CHARS - total_chars
        if remaining <= 0 or len(chosen) >= MAX_APPLY_SUGGESTIONS_TOTAL:
            break
        snippet = suggestion[:remaining]
        chosen.append((line, snippet))
        counts[line] = counts.get(line, 0) + 1
        total_chars += len(snippet)
    return chosen


def get_diagnostic_suggestions(error_lines: list[int],
                               mode: str = "termination"):
    """ALL source-positioned proof errors feed states/Loogle (not just unknowns).

    `try?` and `apply?` are optional extra evidence; their failure never
    prevents Loogle from receiving any available tactic states.
    """
    empty = ([], [], [], [])
    if not error_lines:
        return empty
    source = LEAN_PROJECT / "check.lean"
    anchors, eligible = route_diagnostic_lines(source, error_lines, mode=mode)
    print(f"DIAGNOSTIC ROUTER: {len(anchors)} proof locations, "
          f"{len(eligible)} try?/apply?-eligible tactic lines")
    states = get_tactic_states(anchors, mode=mode) if anchors else []
    inline_states = get_inline_have_states(source, error_lines, mode=mode)
    if inline_states:
        print(f"DIAGNOSTIC ROUTER: {len(inline_states)} failed-inline-have tactic states extracted")
    states = list(dict.fromkeys(states + inline_states))
    print(f"DIAGNOSTIC ROUTER: {len(states)} tactic states extracted")

    try_path = LEAN_PROJECT / "try_check.lean"
    try_lines = create_diagnostic_file(source, try_path, eligible, "try? (max := 1)", mode=mode)
    try_suggestions = []
    if try_lines:
        _, _, raw, _, _ = verify(try_path.name, write_to_file=False)
        try_suggestions = filter_apply_suggestions(
            [(line, msg) for line, msg in raw if line in try_lines])

    resolved = {line for line, _ in try_suggestions}
    apply_lines = [line for line in eligible if line not in resolved]
    apply_suggestions = []
    if apply_lines:
        apply_path = LEAN_PROJECT / "apply_check.lean"
        replaced = create_diagnostic_file(source, apply_path, apply_lines, "apply?", mode=mode)
        if replaced:
            _, _, raw, _, _ = verify(apply_path.name, write_to_file=False)
            apply_suggestions = filter_apply_suggestions(
                [(line, msg) for line, msg in raw if line in replaced])

    loogle_suggestions = (loogle_search.get_loogle_suggestions(states) if states else [])
    return try_suggestions, apply_suggestions, states, loogle_suggestions


UNKNOWN_PATTERN = re.compile(
    r"Unknown (?:constant|identifier)\s+(?:[`‘\']([^`’\']+)[`’\']|([A-Za-z_][\w.]*))", re.I
)


# Lean may pretty-print anonymous/internal hypotheses as h✝², h✝¹, etc.
# These are NOT source-level names. Copying one into a tactic causes Lean to
# report `Unknown identifier h`, not a missing lemma named `h`.
INACCESSIBLE_HYPOTHESIS = re.compile(
    r"(?<![\w.])(?:[A-Za-z_][\w']*)✝[⁰¹²³⁴⁵⁶⁷⁸⁹0-9]*"
)


def inaccessible_hypothesis_references(candidate: str) -> list[str]:
    """Find non-referenceable pretty-printer identifiers in Lean code, not comments."""
    matches = []
    for line in candidate.splitlines():
        code = line.split("--", 1)[0]
        matches.extend(m.group() for m in INACCESSIBLE_HYPOTHESIS.finditer(code))
    return list(dict.fromkeys(matches))


def extract_unknown_identifiers(errors: list[str],
                                source_text: str | None = None) -> list[str]:
    """Track bad declaration names without globally banning local parse artifacts.

    An `Unknown identifier h` caused by a source-level `h✝²` is a failure to
    reference an inaccessible Lean-generated binder. It is *not* proof that
    every subsequent local hypothesis called `h` is invalid.
    """
    lines = source_text.splitlines() if source_text is not None else []
    identifiers = []
    for error in errors:
        pos = re.match(r"line (\d+):(?:\d+|None):", error)
        source_line = (lines[int(pos.group(1)) - 1]
                       if pos and 0 < int(pos.group(1)) <= len(lines) else "")
        for match in UNKNOWN_PATTERN.finditer(error):
            name = match.group(1) or match.group(2)
            if not name:
                continue
            # Single-letter variables are local/contextual and should never
            # become a permanent global ban on subsequent proof candidates.
            if len(name) == 1:
                continue
            # A diagnostic may truncate a hygienic identifier at the dagger.
            if re.search(r"(?<![\w.])" + re.escape(name) + r"✝", source_line):
                continue
            if name not in identifiers:
                identifiers.append(name)
    return identifiers


def clean_termination_proof(text: str) -> str:
    """Remove response wrappers; never attempt to repair Lean syntax here."""
    text = (text or "").strip()
    if not text:
        return ""
    fenced = re.search(r"```(?:lean|lean4)?\s*([\s\S]*?)```", text, re.I)
    if fenced:
        text = fenced.group(1).strip()
    start = re.search(r"(?m)^\s*termination_by\b", text)
    if start:
        text = text[start.start():].lstrip()
    return text.strip()


# A failed direct rewrite is NOT evidence that its theorem is invalid.
# Track *the exact tactic form* separately from confirmed unknown identifiers.
# Only record a one-lemma rw/rewrite on a concrete compiler pattern-match error.
SINGLE_REWRITE = re.compile(
    r"(?<![\w.])(?P<command>rw|rewrite)\s*\[\s*"
    r"(?P<reverse>←\s*)?(?P<lemma>[A-Za-z_][A-Za-z_0-9.']*)\s*\]"
)


def canonical_rewrite(command: str, reverse: str | None, lemma: str) -> str:
    return f"{command} [{'← ' if reverse else ''}{lemma}]"


def rewrite_operations(text: str) -> set[str]:
    """Identify one-lemma rewrite forms, ignoring Lean comments."""
    operations = set()
    for line in text.splitlines():
        code = line.split('--', 1)[0]
        for match in SINGLE_REWRITE.finditer(code):
            operations.add(canonical_rewrite(match['command'], match['reverse'], match['lemma']))
    return operations


def extract_failed_rewrites(lean_func: str, candidate: str,
                            errors: list[str]) -> set[str]:
    """Use compiler-reported source lines, not guesses from the goal text.

    A multi-lemma rewrite is deliberately not banned: we cannot tell which lemma
    in such a sequence failed without more precise diagnostic information.
    """
    lines = (f"import Mathlib\n\n{lean_func}\n\n{candidate}\n").splitlines()
    failed = set()
    for error in errors:
        match = re.match(r"line (\d+):(?:\d+|None):\s*(.*)", error, re.S)
        if not match:
            continue
        message = match[2].lower()
        if not ("rewrite" in message and "did not find an occurrence" in message):
            continue
        index = int(match[1]) - 1
        if 0 <= index < len(lines):
            failed.update(rewrite_operations(lines[index]))
    return failed



def termination_measure(proof: str) -> str | None:
    """Read the expression after `termination_by` for progress tracking.

    This is diagnostic bookkeeping, not an attempt to parse or transform Lean.
    Keep the raw expression in the proof; normalize whitespace only for comparison.
    """
    lines = (proof or "").splitlines()
    for index, line in enumerate(lines):
        match = re.match(r"^\s*termination_by\b(.*)$", line)
        if match is None:
            continue
        expression = match.group(1).split("--", 1)[0].strip()
        if not expression:
            # Support `termination_by` followed by an indented expression.
            for following in lines[index + 1:]:
                expression = following.split("--", 1)[0].strip()
                if expression:
                    break
        return " ".join(expression.split()) if expression else None
    return None


def has_sizeof_omega_failure(errors: list[str]) -> bool:
    """Recognize observed `omega` failures on `sizeOf`/`_sizeOf_1` goals.

    Do not classify unrelated arithmetic errors as a failed measure, and never
    assume a particular mathematical measure or function name in advance.
    """
    return any(
        re.search(r"omega could not prove", error, re.I)
        and re.search(r"\bsizeOf\b|_sizeOf_\d+", error)
        for error in errors
    )


def measure_repair_feedback(blocked_measures: set[str],
                            failure_counts: dict[str, int]) -> str:
    """Escalate from tactic repair to measure redesign, without giving a solved proof."""
    if not blocked_measures:
        return (
            "If the compiler reports `sizeOf` comparisons for an Int-valued "
            "termination expression and arithmetic tactics cannot close them, "
            "consider whether `termination_by` itself is the problem. "
            "A well-founded natural-number measure of remaining work may be "
            "easier to prove than trying `omega` again."
        )
    measures = "\n".join(
        f"- `{m}`: {failure_counts.get(m, 0)} Lean runs failed on sizeOf/omega goals"
        for m in sorted(blocked_measures)
    )
    return f"""MEASURE REDESIGN IS REQUIRED THIS ATTEMPT.
The following `termination_by` measures were tried repeatedly and failed:
{measures}
Do not return any of those exact measures again, even with new `decreasing_by`
tactics or extra local inequalities. You MUST choose a genuinely different,
well-founded termination measure whose value strictly decreases for EVERY
recursive call. Consider a Nat-valued measure reflecting remaining work, and
account for base cases, inclusive bounds and the possibility of negative Int
parameters. Prove the new measure decreases from hypotheses that the program
actually establishes; never invent assumptions. Do not change the function.
Do not just expand `sizeOf` or add more `omega` calls with the old measure."""



def proof_is_safe(candidate: str, current_proof: str, invalid_identifiers: set[str],
                  failed_rewrites: set[str] | None = None,
                  blocked_measures: set[str] | None = None) -> tuple[bool, str]:
    if not re.match(r"^termination_by\b", candidate):
        return False, "response does not start with termination_by"
    if not re.search(r"(?m)^decreasing_by\b", candidate):
        return False, "decreasing_by is missing"
    selected_measure = termination_measure(candidate)
    if selected_measure and selected_measure in (blocked_measures or set()):
        return False, ("response reuses a repeatedly failing termination measure: "
                       + selected_measure)
    if re.search(r"\b(?:sorry|admit|partial|axiom|unsafe)\b", candidate):
        return False, "response uses an unsafe or unproved construct"
    if re.search(r"(?m)^\s*(?:def|theorem|lemma|example|instance|import)\s+", candidate):
        return False, "response adds or modifies a declaration"
    inaccessible = inaccessible_hypothesis_references(candidate)
    if inaccessible:
        return False, (
            "response copies inaccessible Lean-generated hypothesis name(s): "
            + ", ".join(inaccessible)
            + ". Names containing ✝ are display-only; do not use `at h✝²` "
              "or `exact h✝²`. Use tactics that access anonymous hypotheses "
              "without naming them, or explicitly introduce/rename a binder."
        )
    for name in invalid_identifiers:
        if len(name) > 1 and re.search(r"(?<![\w.])" + re.escape(name) + r"(?![\w.])", candidate):
            return False, f"response reuses compiler-rejected identifier {name}"
    repeated = rewrite_operations(candidate) & set(failed_rewrites or ())
    if repeated:
        return False, ("response repeats Lean-rejected direct rewrite(s): "
                       + ", ".join(sorted(repeated)))
    if candidate.strip() == current_proof.strip():
        return False, "response is identical to the previous proof"
    return True, ""


def _lean_compiler_feedback(lean_func: str, proof: str,
                            errors: list[str]) -> str:
    """Turn *observed* Lean failures into repair advice, without guessing lemmas.

    Crucially, source positions are relative to the actual check.lean source,
    not to the proof fragment by itself.
    """
    source_lines = (f"import Mathlib\n\n{lean_func}\n\n{proof}\n").splitlines()
    feedback = []
    seen = set()
    for error in errors:
        match = re.match(r"line (\d+):(?:\d+|None):\s*(.*)", error, re.S)
        if not match:
            continue
        line = int(match.group(1))
        detail = match.group(2)
        source = source_lines[line - 1].strip() if 1 <= line <= len(source_lines) else ''
        if "omega could not prove the goal" in detail.lower() and _inline_have_claim(source):
            feedback.append(
                f"- Line {line}, `{source}`: this local `have` assertion is "
                "NOT established. Check whether it follows from hypotheses, "
                "rather than invoking `omega` again on an unsupported claim. "
                "If division/casts occur, first derive the exact relation with "
                "a Lean-verified lemma. Never assume intermediate bounds."
            )
        elif "rewrite" in detail.lower() and "did not find an occurrence" in detail.lower():
            feedback.append(
                f"- Line {line}, `{source}`: Lean rejected this rewrite because the "
                "pattern did not match the goal. Do NOT repeat the same lemma/direction "
                "with minor cosmetic changes. Consider a different strategy such as "
                "`change` to a definitionally equal Nat expression, a local equality "
                "proved independently, a different theorem, or a suitable arithmetic tactic. "
                "Only use a transformation that actually type-checks."
            )
        elif ("could not unify the conclusion of `@Or.in" in detail or
              "could not unify the conclusion of `Or.in" in detail):
            feedback.append(
                f"- Line {line}, `{source}`: the current goal is not a disjunction. "
                "`Or.inl`/`Or.inr` cannot solve a plain inequality. Inspect the exact "
                "goal shape, and use an existing local bound when it matches."
            )
        elif "simp` made no progress" in detail or "`simp` made no progress" in detail:
            feedback.append(
                f"- Line {line}, `{source}`: simplification had no effect. "
                "Do not repeat this tactic without changing the expression or simp lemmas. "
                "Earlier tactics such as `simp_wf` may already have normalized the goal."
            )
        elif "No goals to be solved" in detail:
            feedback.append(
                f"- Line {line}, `{source}`: an earlier tactic already closed the "
                "goal; remove the redundant next tactic/bullet."
            )
        elif "Type mismatch" in detail or "Application type mismatch" in detail:
            feedback.append(
                f"- Line {line}, `{source}`: the theorem's result differs from "
                "the expected goal type. Check the entire target, not just a shared subterm."
            )
    for item in feedback:
        if item not in seen:
            seen.add(item)
    return "\n".join(dict.fromkeys(feedback)) or "No specific tactic-mismatch feedback."


def _unique_loogle_goals(suggestions: list[dict]) -> list[dict]:
    """Avoid repeating identical theorem plans from mirrored Lean branches.

    Keep retrieval untouched. Only compact evidence for the paid model prompt.
    """
    seen = set()
    result = []
    for item in suggestions:
        if not isinstance(item, dict):
            continue
        key = item.get("abstracted_goal") or item.get("goal")
        if key in seen:
            continue
        seen.add(key)
        result.append(item)
    return result


def build_repair_prompt(
    lean_func: str,
    proof: str,
    errors: list[str],
    tactic_states: list[tuple[int, str]],
    try_suggestions,
    apply_suggestions,
    loogle_suggestions,
    invalid_identifiers: set[str],
    attempt: int,
    total_attempts: int = MAX_ATTEMPTS,
    failed_rewrites: set[str] | None = None,
    rejected_history: list[str] | None = None,
    blocked_measures: set[str] | None = None,
    measure_failure_counts: dict[str, int] | None = None,
    arithmetic_failure_counts: dict[str, int] | None = None,
) -> str:

    error_text = "\n".join(f"- {error}" for error in errors) or "None"

    state_text = "\n\n".join(
        f"line {line}:\n{state}"
        for line, state in tactic_states
    ) or "None"

    try_text = "\n".join(
        f"- line {line}: {suggestion}"
        for line, suggestion in try_suggestions
    ) or "None"

    apply_text = "\n".join(
        f"- line {line}: {suggestion}"
        for line, suggestion in apply_suggestions
    ) or "None"

    invalid_text = "\n".join(
        f"- {identifier}"
        for identifier in sorted(invalid_identifiers)
    ) or "None"

    # This formatter now includes only a small, ranked set of theorem
    # candidates and their exact type signatures returned by Loogle.
    # Full per-line retrieval is kept; collapse identical abstracted goals only
    # in the model prompt to avoid duplicate plans and reduce context noise.
    loogle_text = loogle_search.format_loogle_suggestions(
        _unique_loogle_goals(loogle_suggestions),
        max_candidates=loogle_search.LOOGLE_MAX_LLM_CANDIDATES,
        include_debug=False,
        failed_rewrites=failed_rewrites,
    )

    failed_text = "\n".join(f"- {tactic}" for tactic in sorted(failed_rewrites or ())) or "None"
    rejected_text = "\n".join(f"- {item}" for item in (rejected_history or [])[-5:]) or "None"

    compiler_feedback = _lean_compiler_feedback(lean_func, proof, errors)
    measure_feedback = measure_repair_feedback(
        set(blocked_measures or ()), measure_failure_counts or {})
    assertion_feedback = assertion_strategy_feedback(
        lean_func, proof, errors, arithmetic_failure_counts or {})

    return f"""
You are repairing ONLY the termination proof of a recursive Lean4 function.
This is termination-proof attempt {attempt} of {total_attempts}.

The function body and algorithm are fixed. You may modify only termination_by
and decreasing_by. Return the complete termination proof and nothing else.

ABSOLUTE RULES
- Do not modify the function body, function types, expressions, or recursive calls.
- Do not change the algorithm.
- Do not use sorry, admit, or partial.
- Fix the underlying compiler errors; later errors may be cascading errors.
- Use the tactic states as the authoritative current goals and hypotheses.
- IMPORTANT: Lean's tactic state may show anonymous hypotheses named `h✝²`,
  `h✝¹`, `h✝`, etc. These are INTERNAL PRETTY-PRINTED NAMES, not valid
  source-level identifiers. NEVER paste any name containing `✝` into proof
  code (including `at h✝²`, `exact h✝²`). Doing so yields `Unknown identifier h`.
  Instead use tactics that simplify/use the whole local context without
  referring to inaccessible hypotheses by name (e.g. context-aware `simp_all`),
  or introduce accessible names with appropriate Lean binder tactics.
- Preserve proof sections that already compile unless a change is necessary.
- A failed `have ... := by omega` is an unproved intermediate assertion, NOT a valid hypothesis. Fix or remove the assertion before retrying tactics downstream.
- If an Int division (`.fdiv`) or coercion blocks an arithmetic argument, use the actual goal and Loogle-returned theorem signatures to establish the missing relationship first. Avoid `rfl` for non-definitional equalities.
- For positive-divisor Int floor division `q = a.fdiv k`, distinguish the TWO
  inequalities `k*q ≤ a` and `a < k*q + k`. The first bounds q from ABOVE;
  it cannot by itself prove `lower ≤ q`. If proving that lower bound, seek
  the complementary strict inequality and combine both with integer arithmetic.
  A Lean-verified lemma signature from Loogle is required; never invent names.
- If the compiler continues to show the same `.fdiv` bound goal, change the
  missing division-bound reasoning rather than swapping `omega` for `linarith`
  or repackaging an equivalent incomplete inequality.
- Do not assume integers or sums are nonnegative unless the branch conditions establish that.
- If the current termination measure repeatedly fails on measure-specific goals, reconsider `termination_by`; otherwise focus on the proof strategy.
- Do not use any identifier listed as CONFIRMED INVALID.
- Do not invent theorem names or guess suffixes/prefixes of theorem names.

HOW TO USE LOOGLE EVIDENCE
- The RETRIEVED DECLARATIONS section contains names and type signatures actually returned by the Loogle index.
- A listed declaration is only a candidate; its type must match the current goal and available hypotheses.
- Use the exact declaration name and inspect its displayed signature before applying it.
- A name shown only under POSSIBLE PROOF TRANSFORMATIONS is a heuristic search suggestion, NOT confirmation that the declaration exists. Do not use it unless the exact name also appears under RETRIEVED DECLARATIONS or in a compiler-generated Lean suggestion.
- Prefer a relevant exact signature over a broad name-only search result.
- Do not force an irrelevant Loogle result into the proof.
- If no listed theorem applies, use the current hypotheses and reliable Lean tactics rather than fabricating a lemma.
- A bridge lemma may require rewriting in the appropriate direction; check the equality orientation in its signature.
- A Loogle transformation plan is heuristic; its suggested `rw` command is NOT verified to work with elaborated numerals/casts.
- DIRECT REWRITES that failed Lean pattern matching are FORBIDDEN exact tactic forms, even if Loogle recommends them again.
- The underlying theorem may still be valid! Prefer explicit theorem instantiation and a separately proved local equality, then rewrite by that local equality, or use a different normalization/arithmetical method.
- Do not use `change` unless the new expression really is definitionally equal; if not, establish an equality and use `rw` on that equality instead.
- Do not reapply a forbidden direct rewrite by merely adding whitespace or putting it inside a `first`/`try` block.
- `first` tries branches on the CURRENT goal, not one syntactic branch per recursive call; inspect the actual disjunction/inequality shape.
- Avoid unnecessary intermediate lemmas: if `simp_wf` has already simplified the final goals, use the local bounds directly.
- Loogle results do not replace compiler validation. The repaired proof must compile in the project's actual Lean/Mathlib environment.

REQUIRED OUTPUT
- Start with `termination_by`.
- Include `decreasing_by`.
- Return the COMPLETE termination proof.
- Output only Lean4 code, without Markdown fences or explanations.

============================================================
CONFIRMED INVALID IDENTIFIERS
============================================================
{invalid_text}

============================================================
REWRITES THAT PREVIOUS LEAN RUNS REJECTED (EXACT TACTIC FORMS)
============================================================
{failed_text}
These tactic forms must not appear in the next proof. Their lemma names
remain valid candidates for explicit instantiation or a local equality.

============================================================
TERMINATION MEASURE DIAGNOSIS (FROM ACTUAL COMPILER FAILURES)
============================================================
{measure_feedback}

============================================================
FAILED INLINE ARITHMETIC ASSERTIONS AND STRATEGY FEEDBACK
============================================================
{assertion_feedback}

============================================================
PREVIOUS REJECTED MODEL RESPONSES (NO COMPILER VALIDATION)
============================================================
{rejected_text}

============================================================
FIXED LEAN FUNCTION
============================================================
{lean_func}

============================================================
CURRENT TERMINATION PROOF
============================================================
{proof}

============================================================
COMPILER ERRORS
============================================================
{error_text}

============================================================
COMPILER-GROUNDED REPAIR FEEDBACK
============================================================
{compiler_feedback}

============================================================
TACTIC STATES
============================================================
{state_text}

============================================================
LEAN try? SUGGESTIONS
============================================================
{try_text}

============================================================
LEAN apply? SUGGESTIONS
============================================================
{apply_text}

============================================================
LOOGLE DECLARATION CANDIDATES AND EXACT TYPE SIGNATURES
============================================================
{loogle_text}

============================================================
TASK
============================================================
Repair the termination proof using the evidence above. Return ONLY the complete
corrected termination proof.
""".strip()





system_prompt = """
You are an expert Lean4 termination-proof repair system.
Return only valid Lean4 code in the exact format requested by the user prompt.
Never explain or use Markdown fences. Never use sorry, admit, or partial.
Never modify the fixed function body or algorithm.
Do not invent theorem names. If Loogle declarations are provided, use only their
exact names and only when their displayed signatures fit the current goal.
A heuristic transformation suggestion is not proof that a declaration exists.
Prefer actual compiler errors, tactic states, and verified local suggestions over
memory. The final proof must compile in the project's actual Lean4 + Mathlib setup.
""".strip()





def ask_opus(prompt: str, max_tokens: int = 32000,
             system_override: str | None = None) -> tuple[str, str | None]:
    """Initialize the API client lazily so offline tests need no credentials."""
    global _opus_client
    if _opus_client is None:
        from anthropic import Anthropic
        token = os.getenv("ANTHROPIC_AUTH_TOKEN")
        if not token:
            raise RuntimeError("Missing ANTHROPIC_AUTH_TOKEN in .env")
        base_url = os.getenv("ANTHROPIC_BASE_URL")
        kwargs = {"auth_token": token}
        if base_url:
            kwargs["base_url"] = base_url
        _opus_client = Anthropic(**kwargs)
    with _opus_client.messages.stream(
        model="claude-opus-5-5", max_tokens=max_tokens,
        system=system_override if system_override is not None else system_prompt,
        messages=[{"role": "user", "content": prompt}],
    ) as stream:
        for _ in stream.text_stream:
            pass
        response = stream.get_final_message()
    text = "".join(block.text for block in response.content if block.type == "text")
    return text.strip(), response.stop_reason


# The C/Python->Lean proof target and original proof are intentionally unchanged.
lean_func = """
def binary_search (arr : List Int) (target : Int) : Int :=
  let result := (-1)
  if decide ((Int.ofNat (arr.length)) = 0) then
    let result := (-1)
    result
  else
    let mid := ((Int.ofNat (arr.length)).fdiv 2)
    if decide (arr[Int.toNat mid]! = target) then
      let result := mid
      result
    else
      if decide (arr[Int.toNat mid]! < target) then
        let sub := binary_search ((arr.drop (Int.toNat (mid + 1))).take (Int.toNat ((Int.ofNat (arr.length)) - (mid + 1)))) (target)
        if decide (sub = (-1)) then
          let result := (-1)
          result
        else
          let result := ((sub + mid) + 1)
          result
      else
        let result := binary_search ((arr.drop (Int.toNat 0)).take (Int.toNat (mid - 0))) (target)
        result
""".strip()

proof = """
termination_by arr.length
decreasing_by
  all_goals
    simp_wf
    have hlen : 0 < arr.length := by
      have hne : arr.length ≠ 0 := by
        simp_all
      exact Nat.pos_of_ne_zero hne
    have hmid_nonneg : 0 ≤ (Int.ofNat arr.length).fdiv 2 := by
      apply Int.fdiv_nonneg
      · positivity
      · norm_num
    have hmid_lt : Int.toNat ((Int.ofNat arr.length).fdiv 2) < arr.length := by
      have hmid_lt_int :
          (Int.ofNat arr.length).fdiv 2 < Int.ofNat arr.length := by
        change (Int.ofNat arr.length).fdiv 2 < Int.ofNat arr.length
        apply Int.fdiv_lt_self
        · exact Int.ofNat_pos.mpr hlen
        · norm_num
      have hcast :
          (Int.toNat ((Int.ofNat arr.length).fdiv 2) : Int)
            = (Int.ofNat arr.length).fdiv 2 :=
        Int.toNat_of_nonneg hmid_nonneg
      rw [← hcast] at hmid_lt_int
      exact Int.ofNat_lt.mp hmid_lt_int
    have hk_pos : 0 < Int.toNat ((Int.ofNat arr.length).fdiv 2 + 1) := by
      exact Int.toNat_pos.mpr (by omega)
    simp [List.length_take, List.length_drop]
    first
    | exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hmid_lt
    | exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hlen hk_pos)
""".strip()


def load_checkpoint(path: Path) -> str:
    """Load a past pipeline-generated Lean file without changing the fixed function.

    This deliberately rejects files containing a modified function or extra Lean
    commands, including manually solved `candidate_check_v3.lean` with `#eval`.
    It must be the *automatically generated* check.lean from the chosen attempt.
    """
    text = path.read_text(encoding="utf-8").replace("\r\n", "\n").strip()
    marker = re.search(r"(?m)^termination_by\b", text)
    if marker is None:
        raise ValueError(f"{path}: no top-level termination_by declaration")
    expected = f"import Mathlib\n\n{lean_func}".strip()
    actual = text[:marker.start()].strip()
    if actual != expected:
        raise ValueError(
            f"{path}: function/import differs from this pipeline's fixed test case; "
            "refusing to resume with a changed algorithm"
        )
    candidate = text[marker.start():].strip()
    safe, reason = proof_is_safe(candidate, "", set())
    if not safe:
        raise ValueError(f"{path}: invalid checkpoint: {reason}")
    if re.search(r"(?m)^\s*#(?:eval|check|print)\b", candidate):
        raise ValueError(f"{path}: contains additional Lean commands")
    return candidate


def save_checkpoint(directory: Path, name: str, source_proof: str,
                    target_function: str | None = None) -> Path:
    """Save a standalone Lean file; never overwrite a saved earlier phase."""
    directory.mkdir(parents=True, exist_ok=True)
    destination = directory / name
    if destination.exists():
        raise FileExistsError(
            f"Checkpoint already exists: {destination}. Choose a new --checkpoint-dir "
            "to preserve your experimental history."
        )
    destination.write_text(
        f"import Mathlib\n\n{target_function if target_function is not None else lean_func}\n\n{source_proof.strip()}\n",
        encoding="utf-8"
    )
    return destination


def main(initial_proof: str | None = None,
         max_attempts: int = MAX_ATTEMPTS,
         checkpoint_dir: Path | None = None,
         prior_invalid_identifiers: set[str] | None = None,
         prior_failed_rewrites: set[str] | None = None,
         target_function: str | None = None) -> bool:
    """Repair a proof for an arbitrary translated Lean definition.

    target_function defaults to the original regression case to preserve
    previous behavior and standalone PyCharm runs.
    """
    function_source = target_function if target_function is not None else lean_func
    if max_attempts < 1:
        raise ValueError("max_attempts must be at least one")
    current_proof = initial_proof if initial_proof is not None else proof
    invalid_identifiers: set[str] = set(prior_invalid_identifiers or ())
    failed_rewrites: set[str] = set(prior_failed_rewrites or ())
    rejected_history: list[str] = []
    measure_failure_counts: dict[str, int] = {}
    arithmetic_failure_counts: dict[str, int] = {}
    blocked_measures: set[str] = set()
    success = False
    checkpoint_dir = Path(checkpoint_dir) if checkpoint_dir is not None else None
    if checkpoint_dir is not None:
        checkpoint_dir.mkdir(parents=True, exist_ok=True)
        # Fail before any paid API calls when the destination was used previously.
        if any(checkpoint_dir.iterdir()):
            raise FileExistsError(
                f"Checkpoint directory is not empty: {checkpoint_dir}. "
                "Use a new directory for each experimental phase."
            )
        save_checkpoint(checkpoint_dir, "initial.lean", current_proof, function_source)

    for attempt in range(1, max_attempts + 1):
        print("\n" + "=" * 70)
        print(f"TERMINATION ATTEMPT {attempt}/{max_attempts}")
        print("=" * 70)
        correct, errors, _, error_lines, unknown_lines = verify(
            "check.lean", function_source, current_proof)
        print("FUNCTION + PROOF BEING TESTED:")
        print(function_source)
        print(current_proof)
        print("\nSTEP 1 — COMPILER RESULT")
        print("Success:", correct)
        print("\nErrors:", *(errors or ["None"]), sep="\n")
        print("ALL COMPILER ERROR LINES:", error_lines)
        print("UNKNOWN-IDENTIFIER LINES:", unknown_lines)

        if correct:
            print("\nSUCCESS! Termination proof compiles.")
            success = True
            break

        # On an infrastructure error, do not waste a paid model call.
        if any("Lean command failed" in e or "Lean timed out" in e for e in errors):
            print("\nLean unavailable. Check `lake` and LEAN_PROJECT before repairing.")
            break

        # After repeated compiler-confirmed sizeOf/omega failures with the same
        # measure, stop accepting cosmetic tactic-only revisions. This is only
        # a repair heuristic: Lean remains the final source of truth.
        used_measure = termination_measure(current_proof)
        if used_measure and has_sizeof_omega_failure(errors):
            measure_failure_counts[used_measure] = (measure_failure_counts.get(used_measure, 0) + 1)
            count = measure_failure_counts[used_measure]
            print(f"MEASURE DIAGNOSTIC: `{used_measure}` failed sizeOf/omega {count} time(s).")
            if count >= SIZEOF_MEASURE_STALL_THRESHOLD and used_measure not in blocked_measures:
                blocked_measures.add(used_measure)
                print("MEASURE RECONSIDERATION REQUIRED: change `termination_by`, not just `decreasing_by`.")

        # Track actual failed intermediate claims independently of the
        # termination measure. An arithmetic failure should not force a good
        # Nat-valued measure to be discarded.
        for signature, label in arithmetic_assertion_failures(function_source, current_proof, errors):
            arithmetic_failure_counts[signature] = arithmetic_failure_counts.get(signature, 0) + 1
            count = arithmetic_failure_counts[signature]
            if count >= 2:
                print(f"ARITHMETIC STRATEGY STALLED: {label} (compiler failures: {count})")

        invalid_identifiers.update(extract_unknown_identifiers(
            errors, f"import Mathlib\n\n{function_source}\n\n{current_proof}\n"))
        new_failures = extract_failed_rewrites(function_source, current_proof, errors)
        if new_failures - failed_rewrites:
            print("\nNEW LEAN-REJECTED DIRECT REWRITES:",
                  ", ".join(sorted(new_failures - failed_rewrites)))
        failed_rewrites.update(new_failures)
        print("\nCONFIRMED INVALID IDENTIFIERS:",
              ", ".join(sorted(invalid_identifiers)) or "None")
        print("KNOWN FAILED DIRECT REWRITES:",
              ", ".join(sorted(failed_rewrites)) or "None")

        # IMPORTANT: route ALL compiler-error lines, not unknown_lines.
        try_suggestions, apply_suggestions, tactic_states, loogle_suggestions = (
            get_diagnostic_suggestions(error_lines))

        print("\nSTEP 3 — TACTIC STATES")
        for line, state in tactic_states:
            print(f"line {line}:\n{state}")
        if not tactic_states:
            print("None")
        print("\nSTEP 4 — try? SUGGESTIONS")
        for line, suggestion in try_suggestions:
            print(f"line {line}: {suggestion}")
        if not try_suggestions:
            print("None")
        print("\nSTEP 4 — apply? SUGGESTIONS")
        for line, suggestion in apply_suggestions:
            print(f"line {line}: {suggestion}")
        if not apply_suggestions:
            print("None")
        print("\nSTEP 4 — LOOGLE SUGGESTIONS")
        print(loogle_search.format_loogle_suggestions(
            loogle_suggestions, failed_rewrites=failed_rewrites))

        prompt = build_repair_prompt(
            function_source, current_proof, errors, tactic_states,
            try_suggestions, apply_suggestions, loogle_suggestions,
            invalid_identifiers, attempt, max_attempts,
            failed_rewrites=failed_rewrites,
            rejected_history=rejected_history,
            blocked_measures=blocked_measures,
            measure_failure_counts=measure_failure_counts,
            arithmetic_failure_counts=arithmetic_failure_counts)
        print("\nSTEP 5 — SENDING TO LLM")
        if PRINT_FULL_PROMPT:
            print("\nLLM WILL RECEIVE:\n" + prompt)

        try:
            raw_response, finish_reason = ask_opus(prompt)
        except Exception as exc:
            print(f"Opus request failed: {type(exc).__name__}: {exc}")
            break
        candidate = clean_termination_proof(raw_response)
        print("\nLLM finish reason:", finish_reason)
        print("REPAIRED_PROOF:\n", candidate)
        if finish_reason not in {"end_turn", "stop_sequence", None}:
            print("REJECTED: response may be truncated or incomplete")
            rejected_history.append("Response truncated or incomplete")
            continue
        valid, reason = proof_is_safe(candidate, current_proof,
                                      invalid_identifiers, failed_rewrites,
                                      blocked_measures=blocked_measures)
        if not valid:
            print("REJECTED:", reason)
            rejected_history.append(reason)
            continue
        current_proof = candidate
        if checkpoint_dir is not None:
            path = save_checkpoint(checkpoint_dir, f"attempt_{attempt}.lean", current_proof, function_source)
            print("Saved unverified candidate (Lean check pending):", path)
        print("\nNEW TERMINATION PROOF:\n", current_proof)

    # This final check is essential: the last accepted Opus response must be
    # checked by Lean even if the attempts loop is already exhausted.
    if not success:
        final_correct, final_errors, _, _, _ = verify(
            "check.lean", function_source, current_proof)
        print("\n" + "=" * 70 + "\nFINAL RESULT\n" + "=" * 70)
        if final_correct:
            print("SUCCESS! Termination proof compiles.")
            success = True
        else:
            print(f"FAILED after {max_attempts} attempts.")
            print("\nFinal compiler errors:", *(final_errors or ["None"]), sep="\n")
    if checkpoint_dir is not None:
        path = save_checkpoint(checkpoint_dir, "final.lean", current_proof, function_source)
        metadata = {
            "success": success,
            "max_attempts": max_attempts,
            "confirmed_invalid_identifiers": sorted(invalid_identifiers),
            "failed_direct_rewrites": sorted(failed_rewrites),
            "stalled_termination_measures": sorted(blocked_measures),
            "sizeof_omega_failures_by_measure": measure_failure_counts,
            "failed_inline_arithmetic_assertions": arithmetic_failure_counts,
            "rejected_responses": rejected_history,
            "final_file": str(path),
        }
        (checkpoint_dir / "run_info.json").write_text(
            json.dumps(metadata, indent=2) + "\n", encoding="utf-8"
        )
        print("Final checkpoint:", path)
    return success


# ---------------------------------------------------------------------------
# GENERIC FUNCTIONAL-INDUCTION SEED (Lean is the final verifier)
# This is deliberately NOT a hardcoded binary-search proof. It inspects the
# generated function's explicit parameters and asks Lean to expose its cases.
# ---------------------------------------------------------------------------


def infer_lean_function_call(verified_lean: str) -> tuple[str, list[str]] | None:
    """Find an ordinary `def` and its explicitly bound argument names.

    This conservative parser covers translated functions with named parentheses
    binders and grouped arguments, without confusing a return type with a
    callable argument. For unsupported Lean signatures, callers fall back to
    the original proof-generation path instead of guessing.
    """
    text = re.sub(r"/-.*?-/", " ", verified_lean, flags=re.S)
    text = re.sub(r"(?m)--[^\n]*", "", text)
    match = re.search(
        r"(?m)^\s*(?:noncomputable\s+)?def\s+([A-Za-z_][\w.']*)\b",
        text,
    )
    if not match:
        return None
    name = match.group(1)
    tail = text[match.end():]
    # `:=` ends the definition header (never inspect implementation calls).
    end = tail.find(":=")
    if end < 0:
        return None
    header = tail[:end]
    args: list[str] = []
    index = 0
    while index < len(header):
        char = header[index]
        if char.isspace():
            index += 1
            continue
        if char == ":":  # Reached the return type.
            break
        if char != "(":
            # Explicit unnamed binders and exotic header syntax are not safe
            # to guess. Implicit `{}` and typeclass `[]` binders are skipped.
            if char in "{[":
                open_char, close_char = char, "}" if char == "{" else "]"
                depth = 1
                index += 1
                while index < len(header) and depth:
                    if header[index] == open_char:
                        depth += 1
                    elif header[index] == close_char:
                        depth -= 1
                    index += 1
                if depth:
                    return None
                continue
            return None
        index += 1
        start = index
        depth = 1
        while index < len(header) and depth:
            if header[index] == "(":
                depth += 1
            elif header[index] == ")":
                depth -= 1
            index += 1
        if depth:
            return None
        binding = header[start:index - 1]
        if ":" not in binding:
            return None
        lhs = binding.split(":", 1)[0].strip()
        names = lhs.split()
        if not names or not all(re.fullmatch(r"[A-Za-z_][\w']*", n) for n in names):
            return None
        if "_" in names:
            return None
        args.extend(names)
    return (name, args) if args else None


def build_functional_induction_seed(verified_lean: str) -> str | None:
    """Make a generic tactic skeleton, NOT a verified correctness proof."""
    call = infer_lean_function_call(verified_lean)
    if not call:
        return None
    name, args = call
    return "by\n  fun_induction " + " ".join([name, *args])


def classify_functional_induction_result(success: bool, errors: list[str]) -> str:
    """Only compiler-confirmed unsolved cases count as a usable induction seed."""
    if success:
        return "verified"
    if errors and all("unsolved goals" in e.lower() for e in errors):
        return "cases"
    return "unsupported"


# ---------------------------------------------------------------------------
# COMPILER-FIRST GENERIC CORRECTNESS TACTICS
# Each candidate is assembled from a parsed function signature, never from a
# specific problem name or theorem. A candidate is accepted ONLY if Lean
# checks the complete immutable function + theorem + proof with no errors.
# ---------------------------------------------------------------------------


def generic_functional_induction_proofs(verified_lean: str) -> list[str]:
    """Small, bounded family of reusable induction/tactic combinations.

    These are *hypotheses*, not formal proofs until compiled by Lean. We do not
    synthesize proof steps or declarations from untrusted theorem contents.
    """
    seed = build_functional_induction_seed(verified_lean)
    call = infer_lean_function_call(verified_lean)
    if seed is None or call is None:
        return []
    name, _args = call
    # `infer_lean_function_call` accepts only identifier-like names; the
    # patterns below therefore cannot introduce arbitrary Lean commands.
    simplification = f"simp_all [{name}]"
    candidates = [
        # First normalize any branch-local `if`, but do not fail on an
        # unconditional base case. `omega` can then use the concrete
        # branch facts and the functional induction hypothesis.
        seed + f" <;> (try split_ifs) <;> {simplification} <;> omega",
        seed + f" <;> (try split_ifs) <;> omega",
        seed + f" <;> {simplification} <;> (try split_ifs) <;> omega",
        # Keep the previously working list-sum and general tactics as fallbacks.
        seed + f" <;> {simplification}",
        seed + f" <;> {simplification} <;> omega",
        seed + f" <;> {simplification} <;> aesop",
        seed + f" <;> simp_all [{name}, Nat.add_assoc] <;> omega",
        seed + f" <;> simp_all [{name}, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> omega",
        seed + f" <;> split_ifs <;> {simplification} <;> omega",
        seed + f" <;> (try split_ifs) <;> simp_all [{name}, Nat.add_assoc] <;> omega",
    ]
    return list(dict.fromkeys(candidates))


def try_generic_correctness_proofs(verified_function: str, theorem: str
                                   ) -> tuple[str | None, list[dict]]:
    """Compiler-check generic tactics before any model/network requests.

    Uses fresh temporary Lean filenames, deletes them even on exception, and
    returns a proof ONLY when the complete theorem compiles. The trial records
    distinguish a true theorem proof from an induction scaffold.
    """
    attempts: list[dict] = []
    for index, proof in enumerate(generic_functional_induction_proofs(verified_function), 1):
        safe, reason = correctness_proof_is_safe(proof, "", set())
        if not safe:
            attempts.append({"candidate": index, "lean_verified": False,
                             "errors": ["Rejected by proof safety check: " + reason]})
            continue
        check_name = "correctness_generic_" + uuid4().hex[:12] + ".lean"
        try:
            passed, errors, *_ = verify(check_name, verified_function, theorem + " := " + proof)
        finally:
            (LEAN_PROJECT / check_name).unlink(missing_ok=True)
        attempts.append({"candidate": index, "lean_verified": bool(passed),
                         "classification": classify_functional_induction_result(passed, errors),
                         "errors": errors[:8]})
        if passed:
            return proof, attempts
        if any("Lean command failed" in e or "Lean timed out" in e for e in errors):
            break
    return None, attempts


def find_matching_verified_correctness_proof(
    verified_lean: str,
    theorem_statement: str,
    run_root: Path | None = None,
) -> tuple[str, Path] | None:
    """Find a previously saved proof for the EXACT same function and theorem.

    This function never treats a filename as evidence of correctness: its caller
    MUST recompile the extracted proof with Lean before accepting it. The
    exact-text prefix match also forbids reusing a proof for a changed
    function, termination block, assumptions or theorem proposition.

    Searches only a bounded number of first-level historical run directories;
    no recursive traversal of arbitrary files and no external lookups.
    """
    root = (Path(run_root) if run_root is not None
            else Path(__file__).resolve().parent / "runs" / "full_pipeline")
    if not root.is_dir():
        return None
    function = _verified_function_body(verified_lean)
    theorem = _check_theorem_header(theorem_statement)
    prefix = function + "\n\n" + theorem + " := "
    try:
        paths = sorted(root.glob("*/VERIFIED_CORRECTNESS.lean"),
                       key=lambda p: p.stat().st_mtime, reverse=True)[:100]
    except OSError:
        return None
    for path in paths:
        try:
            if path.stat().st_size > 256_000:
                continue
            text = path.read_text(encoding="utf-8").lstrip("\ufeff")
        except (OSError, UnicodeError):
            continue
        text = re.sub(r"^\s*import\s+Mathlib\s*\n", "", text, count=1).strip()
        if not text.startswith(prefix):
            continue
        proof = clean_correctness_proof(text[len(prefix):].strip())
        safe, _ = correctness_proof_is_safe(proof, "", set())
        if safe:
            return proof, path
    return None


# ---------------------------------------------------------------------------
# CORRECTNESS-THEOREM REPAIR
# Retains the exact verified function, termination proof and theorem header.
# Reuses the compiler, tactic-state extraction, Loogle and failed-tactic memory.
# ---------------------------------------------------------------------------

CORRECTNESS_SYSTEM_PROMPT = """You repair ONLY the tactic proof of a fixed Lean4 theorem.
The verified function, its termination proof, and theorem statement are immutable.
Return only valid Lean4 code starting with `by`.
Never introduce sorry, admit, axioms, unsafe definitions or new declarations.
Use real Lean diagnostics and actual Loogle declaration signatures, never invented names.
When a `split` tactic fails because an `if` lies under a local `have`/`let`
binding, normalize the goal (e.g. `dsimp only`) before trying another `split`.
In a `Nat.strong_induction_on` case, check that `ih` is a FUNCTION,
not a Nat index. For `| h n ih =>`, `n` is the index and `ih` the hypothesis.
Use only the actual arguments shown by the induction-hypothesis type in Lean.
Prefer `fun_induction function_name explicit_args` when the compiler confirms
that it exposes function cases. Name cases with `with | caseN ... =>` as needed,
using ACTUAL branch binders and recursive induction hypotheses from Lean.
Do not switch to a manually invented measure induction merely because
some `fun_induction` cases are currently unsolved.
When using `Int.mul_fdiv_self_le`, do not append an extra positional `(left + right)`
after the positivity proof; its dividend is an implicit argument.
When Lean prints a `getD 0` expression where a `lst[i]!` expression is required,
do NOT invent names for `List.getElem!`/`Int.toNat` theorems. In suitable
cases `simpa only [decide_eq_true_eq] using heq` solves the equality goal;
verify it with Lean. For an Int floor-div midpoint, establish BOTH positive-
divisor inequalities if `omega` cannot infer either side, not just one.
Return ONLY Lean code, not explanations or fenced code blocks.
""".strip()


def clean_correctness_proof(text: str) -> str:
    """Normalize one *complete* Lean proof, with safe fenced-output recovery.

    Opus sometimes ignores the code-only instruction and wraps its proposal in
    prose plus a fenced Lean block. Extract ONLY when there is precisely one
    complete Lean/unlabelled fence and the extracted text starts with `by`.
    Never extract a theorem declaration or silently combine multiple blocks.
    correctness_proof_is_safe() still validates the extracted result before use.
    """
    text = (text or "").strip()
    fences = list(re.finditer(
        r"(?ms)^[ \t]*```(?P<lang>lean4?|)[ \t]*\n"
        r"(?P<body>.*?)^[ \t]*```[ \t]*$", text, re.I
    ))
    # A partial or ambiguous response is deliberately left unchanged so the
    # normal safety filter rejects it without silently discarding source code.
    if len(fences) == 1 and text.count("```") == 2:
        body = fences[0].group("body").strip()
        if re.match(r"^by(?:\s|$)", body):
            text = body
    elif "```" not in text and not re.match(r"^by(?:\s|$)", text):
        # The model sometimes emits prose followed by ONE standalone Lean
        # proof. Recover only an unambiguous trailing `by` block. Safety
        # filtering and actual Lean compilation are still mandatory.
        starts = list(re.finditer(r"(?m)^by[ \t]*$", text))
        if len(starts) == 1:
            text = text[starts[0].start():].strip()
    # Keep proof tactics on independent source lines for diagnostic routing.
    # A one-line `by omega` has no tactic line after `:= by` in the Lean file.
    if "\n" not in text and re.match(r"^by[ \t]+\S", text):
        text = "by\n  " + text[3:].strip()
    return text


def correctness_proof_is_safe(candidate: str, current_proof: str,
                              invalid_identifiers: set[str],
                              failed_rewrites: set[str] | None = None) -> tuple[bool, str]:
    if not re.match(r"^by(?:\s|$)", candidate):
        return False, "correctness response must start with `by` (theorem header is fixed)"
    # Lean's kernel rejects incomplete proof terms; prevent placeholder proofs
    # and any response that could try to modify declarations or options.
    if re.search(r"\b(?:sorry|admit|sorryAx|axiom|unsafe|partial)\b", candidate):
        return False, "response uses an unsafe or unproved construct"
    if re.search(r"(?m)^\s*(?:theorem|lemma|def|example|instance|import|namespace|section|end|set_option|attribute)\b", candidate):
        return False, "response tries to introduce or modify a declaration"
    if re.search(r"(?m)^\s*#(?:eval|check|print)\b", candidate):
        return False, "response contains extra Lean commands"
    inaccessible = inaccessible_hypothesis_references(candidate)
    if inaccessible:
        return False, (
            "response copies inaccessible Lean-generated hypothesis name(s): "
            + ", ".join(inaccessible)
            + ". These pretty-printed ✝ names cannot be referenced by tactics."
        )
    for name in invalid_identifiers:
        if len(name) > 1 and re.search(r"(?<![\w.])" + re.escape(name) + r"(?![\w.])", candidate):
            return False, f"response reuses compiler-rejected identifier {name}"
    repeated = rewrite_operations(candidate) & set(failed_rewrites or ())
    if repeated:
        return False, "response repeats Lean-rejected rewrite(s): " + ", ".join(sorted(repeated))
    if candidate.strip() == current_proof.strip():
        return False, "response is identical to the previous proof"
    return True, ""


def _verified_function_body(text: str) -> str:
    """Remove just a leading import; compilation re-adds Mathlib exactly once."""
    text = text.strip()
    text = re.sub(r"^import\s+Mathlib\s*\n", "", text).strip()
    if not text or not re.match(r"^(?:def|noncomputable\s+def)\b", text):
        raise ValueError("Expected an already verified Lean function definition")
    return text


def _check_theorem_header(theorem: str) -> str:
    theorem = theorem.strip()
    if not re.match(r"^theorem\s+[A-Za-z_][\w.']*\b", theorem):
        raise ValueError("Expected a Lean theorem declaration starting with `theorem NAME`")
    if ":=" in theorem or not re.search(r"\s:\s", theorem):
        raise ValueError("Theorem must be a fixed statement without `:=` or proof")
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|partial)\b", theorem):
        raise ValueError("Theorem statement contains forbidden content")
    additional_lines = theorem.split("\n")[1:]
    if any(re.match(r"^\s*(?:import|def|lemma|example|instance|theorem|#)\b", line)
           for line in additional_lines):
        raise ValueError("Theorem header contains an additional declaration")
    return theorem


def correctness_induction_type_diagnostic(errors: list[str], proof: str) -> str:
    """Explain an observed Nat-induction/Int-target mismatch before tactic repair.

    Lean may fail to construct a tactic state for this elaboration error, so
    Loogle and try?/apply? cannot guide the model. This is a compiler-derived
    diagnostic, NOT a claim that a revised induction will already compile.
    """
    invalid_target = any(
        re.search(r"Invalid target:", e, re.I)
        and re.search(r"has type\s*\u2124", e)
        and re.search(r"expected to have type\s*\u2115", e)
        for e in errors
    )
    if not invalid_target:
        return ""
    lines = [line.strip() for line in proof.splitlines()
             if re.search(r"\binduction\b.*\busing\s+Nat\.strong_induction_on\b", line)]
    if not lines:
        return (
            "Lean has an Int-to-Nat induction-target type error. Find the "
            "induction scrutinee: Nat.strong_induction_on expects a Nat, not an Int. "
            "Repair the induction setup before changing branch tactics."
        )
    return (
        "CRITICAL TYPE ERROR — FIX THE INDUCTION SETUP FIRST.\n"
        "The compiler says the induction target has type Int (\u2124), but "
        "Nat.strong_induction_on requires Nat (\u2115).\n"
        "Offending induction line(s):\n- " + "\n- ".join(lines) + "\n"
        "The expression `right - left + 1` has type Int because the bounds "
        "are Int. Merely changing inner tactics, `ih` arguments, `omega`, or "
        "Loogle lemmas cannot fix this elaboration error.\n"
        "REPLACE the invalid induction command with a type-correct induction "
        "scheme. If using Nat.strong_induction_on, its induction target must be "
        "a genuinely Nat-valued term, e.g. `(right - left + 1).toNat`, and "
        "the generalized variables and induction hypothesis must be set up "
        "correctly; using `.toNat` alone does not guarantee the full proof. "
        "Alternatively choose a sound function/termination induction approach.\n"
        "Do NOT retain the same invalid induction line in the next candidate."
    )


def correctness_split_let_diagnostic(errors: list[str]) -> str:
    """Explain a `split` failure caused by a local let/`have` in the goal.

    Lean can report the goal even if the diagnostic trace-state tool did not
    extract any usable tactic states. This is a suggestion for the LLM to test,
    not an assertion that the entire corrected theorem will compile.
    """
    diagnostic = "\n".join(errors)
    if not (re.search(r"Tactic [`']?split[`']? failed", diagnostic, re.I)
            and re.search(r"Could not split an [`']?if[`']? or [`']?match[`']?", diagnostic, re.I)
            and re.search(r"\b(?:have|let)\s+[A-Za-z_]\w*\s*:=", diagnostic)
            and re.search(r"\bif\s+", diagnostic)):
        return ""
    return (
        "STRUCTURAL GOAL ERROR — NORMALIZE LOCAL BINDINGS BEFORE SPLITTING.\n"
        "The compiler's goal contains a local expression such as "
        "`have mid := ...; if ... then ... else ...`. "
        "A bare `split` could not reach that nested conditional.\n"
        "After unfolding the function and handling the outer branch, try "
        "`dsimp only` on the CURRENT GOAL to reduce the local let/`have` "
        "binding, and THEN use `split` if an `if` is exposed. Alternatively "
        "use a justified `change` to a definitionally equal if-expression. "
        "Verify the tactic order in Lean; do not assume this completes the proof.\n"
        "A separate `let mid := ...` tactic only introduces a local alias; "
        "it does NOT by itself rewrite an already existing `have mid := ...` "
        "in the goal. Do not spend iterations changing only inner `omega`, "
        "induction-hypothesis applications, or unrelated lemmas.\n"
        "Return the ENTIRE proof as raw Lean code beginning with `by`. "
        "No introduction, explanations, or Markdown fences."
    )


def correctness_strong_induction_binder_diagnostic(errors: list[str], proof: str) -> str:
    """Explain the observed IH-is-Nat error, not a generic arithmetic failure.

    With `induction ... using Nat.strong_induction_on`, Lean's `| _ ih =>`
    binds the Nat index to `ih` and leaves the actual strong-induction
    hypothesis unnamed. The suggestion is compiler-grounded but must still
    be compiled by Lean to establish it works in a particular proof.
    """
    error_text = "\n".join(errors)
    if not (re.search(r"Function expected at\s+ih", error_text, re.I)
            and re.search(r"(term|expression) has type\s*(?:\u2115|Nat)", error_text, re.I)
            and "Nat.strong_induction_on" in proof
            and re.search(r"(?m)^\s*\|\s*_\s+ih\s*=>", proof)):
        return ""
    return (
        "CRITICAL STRONG-INDUCTION CASE BINDER ERROR.\n"
        "The compiler reports `ih : Nat` (`\u2115`): this `ih` is the induction "
        "INDEX, not the induction hypothesis. The proof uses `| _ ih =>`, "
        "leaving the induction hypothesis anonymous.\n"
        "For `induction ... using Nat.strong_induction_on with`, a suitable "
        "case pattern is `| h n ih =>` (case label `h`, Nat index `n`, "
        "induction hypothesis `ih`). Check the actual Lean context after "
        "changing the binder; do not assume the rest of the proof works.\n"
        "Then apply the IH according to its type in the tactic state. If "
        "`lst`, `target`, and `h_sorted` were NOT generalized, do not pass "
        "them again. A typical application would be "
        "`ih _ h_dec left newRight h_bounds'`, but check the exact binder order.\n"
        "DO NOT spend another attempt on `omega` or midpoint bounds without "
        "first fixing the induction hypothesis's binder."
    )


def repair_strong_induction_case_binder(proof: str, errors: list[str]) -> str | None:
    """Suggest the ONE syntactic binder change justified by the Lean error.

    Never auto-correct induction if the compiler has not diagnosed `ih : Nat`;
    a valid strong-induction proof may use different local binder names.
    """
    if not correctness_strong_induction_binder_diagnostic(errors, proof):
        return None
    fixed, n = re.subn(r"(?m)^(\s*)\|\s*_\s+ih\s*=>",
                       r"\1| h n ih =>", proof, count=1)
    return fixed if n == 1 and fixed != proof else None


def correctness_floor_division_application_diagnostic(errors: list[str]) -> str:
    """Target recurring Lean type errors for integer floor-division lemmas."""
    raw = "\n".join(errors)
    notes = []
    if (re.search(r"Function expected at.*?Int\.(?:mul_fdiv_self_le|lt_mul_fdiv_self_add)",
                  raw, re.S | re.I)
            and re.search(r"this term has type", raw, re.I)):
        notes.append(
            "INT.FDIV LEMMA WAS APPLIED TO AN EXTRA POSITIONAL ARGUMENT. "
            "The `x` and `k` parameters of `Int.mul_fdiv_self_le` and "
            "`Int.lt_mul_fdiv_self_add` are implicit; after passing the "
            "proof `(0 : Int) < 2`, the result is a proposition, not a "
            "function accepting `(left + right)`. Instead, if necessary, "
            "instantiate implicit arguments by NAME, e.g. "
            "`Int.mul_fdiv_self_le (x := left + right) (k := 2) pos_two`. "
            "Let Lean check the exact signature."
        )
    if (re.search(r"Int\.fdiv_nonneg", raw)
            and re.search(r"has type\s*\(0\s*:\s*\u2115\).*?expected to have type\s*\(0\s*:\s*\u2124\)",
                          raw, re.S)):
        notes.append(
            "INT/NAT LITERAL MISMATCH. The proof of positivity for the "
            "Int divisor must be about `Int`, e.g. "
            "`(by omega : (0 : Int) <= (2 : Int))`, not a Nat inequality."
        )
    return "\n".join(notes)


def correctness_midpoint_alias_diagnostic(errors: list[str], proof: str) -> str:
    """Do not treat an unrelated local Int name as an equality hypothesis."""
    raw = "\n".join(errors)
    if not ("have h_mid :=" in proof and
            "omega could not prove the goal" in raw and
            "h_mid" in raw and ".fdiv" in raw):
        return ""
    return (
        "MIDPOINT ALIAS NOT LINKED IN ARITHMETIC CONTEXT. The tactic "
        "`have h_mid := (left + right).fdiv 2` creates a term of type Int, "
        "not a named equality that omega can automatically substitute. "
        "Either use the original `(left + right).fdiv 2` expression throughout, "
        "or expose the definitional equality explicitly (`dsimp [h_mid]` "
        "at the relevant goal/hypotheses, or an equivalent `change`). "
        "Do not add unsupported `omega` calls until the two expressions "
        "have been aligned."
    )


def unchanged_failed_correctness_induction(
    current_proof: str, candidate: str, errors: list[str]
) -> bool:
    """Reject cosmetic changes when Lean has rejected the induction header."""
    if not correctness_induction_type_diagnostic(errors, current_proof):
        return False
    pattern = re.compile(
        r"(?m)^\s*induction\s+.+?\s+using\s+Nat\.strong_induction_on\b[^\n]*"
    )
    previous = pattern.search(current_proof)
    proposed = pattern.search(candidate)
    return bool(previous and proposed and
                " ".join(previous.group().split()) ==
                " ".join(proposed.group().split()))


def correctness_functional_induction_diagnostic(errors: list[str], proof: str) -> str:
    """Explain usable compiler-generated cases without claiming a proof."""
    if not re.search(r"\bfun_induction\b", proof):
        return ""
    if not errors:
        return ""
    joined = "\n".join(errors)
    if "unsolved goals" in joined:
        cases = list(dict.fromkeys(re.findall(r"(?m)^case (case\d+)", joined)))
        return (
            "Lean accepted `fun_induction` and exposed recursive cases "
            + ("(" + ", ".join(cases) + ")" if cases else "")
            + ". Solve EACH case using the actual hypotheses and induction "
              "hypotheses displayed in the compiler output. Write a COMPLETE "
              "replacement `by` proof, using explicit case binders rather than "
              "copying display-only `✝` names. `unsolved goals` is NOT proof "
              "verification. If a recursive case provides an IH, establish its "
              "side conditions and apply it; do not invent a separate measure."
        )
    return (
        "This proof uses `fun_induction`, but Lean also reported tactic/type "
        "errors. Fix the concrete errors; do not assume the scaffold is verified."
    )


def build_correctness_repair_prompt(
    verified_function: str, theorem: str, current_proof: str,
    errors: list[str], tactic_states: list[tuple[int, str]],
    try_suggestions, apply_suggestions, loogle_suggestions,
    invalid_identifiers: set[str], attempt: int, total_attempts: int,
    failed_rewrites: set[str], rejected_history: list[str],
) -> str:
    loogle_text = loogle_search.format_loogle_suggestions(
        _unique_loogle_goals(loogle_suggestions),
        max_candidates=loogle_search.LOOGLE_MAX_LLM_CANDIDATES,
        include_debug=False, failed_rewrites=failed_rewrites,
    )
    source = theorem + " := " + current_proof
    return f"""Repair ONLY the tactic proof of the following Lean4 correctness theorem.
Attempt {attempt} of {total_attempts}.

FIXED ITEMS — YOU MUST NOT CHANGE:
- The verified Lean function, its termination_by and decreasing_by.
- The theorem header, parameters, hypotheses and mathematical proposition.
- Do not weaken the theorem, add assumptions, change the algorithm or invent axioms.
- No sorry, admit, partial, unsafe, new declarations or Markdown.
- Return ONLY the complete proof beginning with `by` (NOT the theorem header).
- Respect every Lean tactic-state goal and distinguish type errors in the theorem
  statement from tactic failures. Report only code; no speculative proof claims.
- `h✝²` and other tactic-state names containing `✝` are INTERNAL
  display-only hypothesis names. NEVER write them in proof code; Lean reports
  `Unknown identifier h`. Use the context without directly referring to them,
  or introduce accessible binder names using legitimate Lean tactics.
- Loogle names/signatures are evidence, NOT proof the tactic will work.
- A rejected direct rewrite is forbidden in that exact form, but its theorem may
  still be used as an explicitly instantiated local equality.
- Do not repeat known-invalid identifiers, rejected rewrites or duplicate output.
- `first` tries tactics on the CURRENT goal, not on separate recursive calls.

VERIFIED LEAN FUNCTION (IMMUTABLE):
{verified_function}

FIXED THEOREM STATEMENT (IMMUTABLE):
{theorem}

CURRENT PROOF TO REPAIR:
{current_proof}

COMPILER ERRORS:
{chr(10).join('- ' + e for e in errors) or 'None'}

COMPILER-GROUNDED FEEDBACK:
{_lean_compiler_feedback(verified_function, source, errors)}

INDUCTION TYPE-ERROR DIAGNOSTIC (FIX BEFORE INNER TACTICS):
{correctness_induction_type_diagnostic(errors, current_proof) or 'None'}

NESTED LET/IF SPLIT DIAGNOSTIC (FIX BEFORE BRANCH TACTICS):
{correctness_split_let_diagnostic(errors) or 'None'}

STRONG INDUCTION BINDER DIAGNOSTIC (FIX BEFORE INNER TACTICS):
{correctness_strong_induction_binder_diagnostic(errors, current_proof) or 'None'}

INT.FDIV LEMMA APPLICATION DIAGNOSTIC:
{correctness_floor_division_application_diagnostic(errors) or 'None'}

MIDPOINT ALIAS DIAGNOSTIC:
{correctness_midpoint_alias_diagnostic(errors, current_proof) or 'None'}

FUNCTIONAL INDUCTION CASE DIAGNOSTIC:
{correctness_functional_induction_diagnostic(errors, current_proof) or 'None'}

CURRENT TACTIC STATES:
{chr(10).join('line ' + str(line) + ':\n' + state for line, state in tactic_states) or 'None'}

LEAN try? SUGGESTIONS:
{chr(10).join(f'line {line}: {item}' for line, item in try_suggestions) or 'None'}

LEAN apply? SUGGESTIONS:
{chr(10).join(f'line {line}: {item}' for line, item in apply_suggestions) or 'None'}

LOOGLE DECLARATIONS AND EXACT SIGNATURES:
{loogle_text}

CONFIRMED INVALID IDENTIFIERS:
{chr(10).join('- ' + s for s in sorted(invalid_identifiers)) or 'None'}

COMPILER-REJECTED DIRECT REWRITES:
{chr(10).join('- ' + s for s in sorted(failed_rewrites)) or 'None'}

RECENT REJECTED RESPONSES:
{chr(10).join('- ' + s for s in rejected_history[-5:]) or 'None'}

Return ONLY the corrected `by` proof.
""".strip()


def save_correctness_checkpoint(directory: Path, name: str, verified_function: str,
                                theorem: str, proof_body: str) -> Path:
    """Save immutable function/theorem prefix and current proof together."""
    directory.mkdir(parents=True, exist_ok=True)
    destination = directory / name
    if destination.exists():
        raise FileExistsError(f"Refusing to overwrite checkpoint: {destination}")
    destination.write_text(
        "import Mathlib\n\n" + verified_function.strip() + "\n\n" +
        theorem.strip() + " := " + proof_body.strip() + "\n", encoding="utf-8"
    )
    return destination


def repair_correctness(verified_lean: str, theorem_statement: str,
                       initial_proof: str, max_attempts: int = MAX_ATTEMPTS,
                       checkpoint_dir: Path | None = None) -> bool:
    """Compiler-grounded proof repair without editing the fixed theorem.

    Assumes caller has already compiled/verified the function. This routine
    never treats theorem generation as verification of the intended semantics.
    """
    if max_attempts < 1:
        raise ValueError("max_attempts must be positive")
    verified_function = _verified_function_body(verified_lean)
    theorem = _check_theorem_header(theorem_statement)
    current_proof = clean_correctness_proof(initial_proof)
    valid, reason = correctness_proof_is_safe(current_proof, "", set())
    if not valid:
        raise ValueError(f"Invalid initial theorem proof: {reason}")
    checkpoint = Path(checkpoint_dir) if checkpoint_dir is not None else None
    if checkpoint is not None:
        checkpoint.mkdir(parents=True, exist_ok=True)
        if any(checkpoint.iterdir()):
            raise FileExistsError(f"Checkpoint directory not empty: {checkpoint}")
        save_correctness_checkpoint(checkpoint, "initial.lean", verified_function, theorem, current_proof)

    # Proof reuse is a GENERIC exact-match shortcut, not a binary-search
    # proof template. Recheck the complete immutable function and theorem in
    # the pinned Lean environment, even if the source file says VERIFIED.
    cache_hit = find_matching_verified_correctness_proof(verified_function, theorem)
    if cache_hit is not None:
        cached_proof, cached_path = cache_hit
        probe_name = "correctness_cache_" + uuid4().hex[:10] + ".lean"
        try:
            cache_ok, cache_errors, *_ = verify(
                probe_name, verified_function, theorem + " := " + cached_proof)
        finally:
            (LEAN_PROJECT / probe_name).unlink(missing_ok=True)
        if cache_ok:
            print("LEAN-VERIFIED EXACT PROOF REUSE:", cached_path)
            print("No Opus or Loogle calls required for this unchanged theorem.")
            if checkpoint is not None:
                final = save_correctness_checkpoint(
                    checkpoint, "final.lean", verified_function, theorem, cached_proof)
                (checkpoint / "final_proof.txt").write_text(
                    cached_proof + "\n", encoding="utf-8")
                (checkpoint / "run_info.json").write_text(
                    json.dumps({"success": True, "mode": "correctness",
                                "cache_verified_by_lean": True,
                                "cache_source": str(cached_path),
                                "attempt_limit": max_attempts,
                                "fixed_theorem": theorem,
                                "final_file": str(final)}, indent=2) + "\n",
                    encoding="utf-8")
            return True
        print("Saved proof failed current Lean verification; ignoring cache hit:")
        print("\n".join(cache_errors[:6]))

    # Compiler-first, no-model proof discovery for previously unseen
    # recursive functions. This is independent of the exact-proof cache and
    # never substitutes an unverified scaffold for a completed theorem.
    generic_proof, generic_attempts = try_generic_correctness_proofs(
        verified_function, theorem)
    if checkpoint is not None:
        (checkpoint / "generic_preflight.json").write_text(
            json.dumps(generic_attempts, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
    if generic_proof is not None:
        print("LEAN-VERIFIED GENERIC FUN_INDUCTION PROOF (zero Opus requests)")
        if checkpoint is not None:
            final = save_correctness_checkpoint(
                checkpoint, "final.lean", verified_function, theorem, generic_proof)
            (checkpoint / "final_proof.txt").write_text(generic_proof + "\n", encoding="utf-8")
            (checkpoint / "run_info.json").write_text(
                json.dumps({"success": True, "mode": "correctness",
                            "generic_lean_verified": True, "opus_requests": 0,
                            "fixed_theorem": theorem, "final_file": str(final)},
                           indent=2) + "\n", encoding="utf-8")
        return True
    print("GENERIC FUN_INDUCTION PREFLIGHT:", len(generic_attempts),
          "compiler-checked candidates; none verified" if generic_attempts else "not applicable")

    invalid_identifiers: set[str] = set()
    failed_rewrites: set[str] = set()
    rejected_history: list[str] = []
    success = False
    binder_repair_attempted = False
    for attempt in range(1, max_attempts + 1):
        print("\n" + "=" * 70)
        print(f"CORRECTNESS-PROOF ATTEMPT {attempt}/{max_attempts}")
        print("=" * 70)
        composed = theorem + " := " + current_proof
        correct, errors, _, error_lines, unknown_lines = verify(
            "check.lean", verified_function, composed)
        print("Lean success:", correct)
        print("Errors:", *(errors or ["None"]), sep="\n")
        print("Error lines:", error_lines)
        print("Unknown-identifier lines:", unknown_lines)
        if correct:
            success = True
            print("SUCCESS! Correctness theorem proof compiles.")
            break
        if any("Lean command failed" in e or "Lean timed out" in e for e in errors):
            print("Lean unavailable; stopping before paid model requests.")
            break

        # A compiler-observed `ih : Nat` is a case-binder error, not an
        # arithmetic theorem error. Recheck a *single* local syntactic repair
        # against Lean before using another Opus request. Never trust it without
        # compilation, and leave the old proof unchanged if the fix introduces
        # a syntax error or fails to remove the original binder error.
        if not binder_repair_attempted:
            suggested = repair_strong_induction_case_binder(current_proof, errors)
            if suggested is not None:
                binder_repair_attempted = True
                print("BINDER REPAIR PREFLIGHT: Lean reported `ih : Nat`. "
                      "Checking an explicit `n ih` case binder without calling Opus...")
                b_ok, b_err, _, b_lines, b_unknown = verify(
                    "check.lean", verified_function, theorem + " := " + suggested)
                unchanged_binder_error = bool(
                    correctness_strong_induction_binder_diagnostic(b_err, suggested)
                    or re.search(r"unknown alternative|unexpected token|invalid tactic", "\n".join(b_err), re.I)
                )
                if not unchanged_binder_error and not any(
                    "Lean command failed" in e or "Lean timed out" in e for e in b_err
                ):
                    current_proof = suggested
                    correct, errors, error_lines, unknown_lines = b_ok, b_err, b_lines, b_unknown
                    print("BINDER REPAIR PREFLIGHT: accepted for further repair "
                          "after Lean recheck (not necessarily proven).")
                    if checkpoint is not None:
                        save_correctness_checkpoint(
                            checkpoint, "case_binder_preflight.lean", verified_function,
                            theorem, current_proof)
                    if correct:
                        success = True
                        print("SUCCESS! Auto-corrected induction case proof compiles.")
                        break
                else:
                    print("BINDER REPAIR PREFLIGHT: did not resolve compiler "
                          "issue; kept prior proof.")
                    # Re-establish original current candidate in check.lean so
                    # subsequent diagnostic tools use the same source as errors.
                    verify("check.lean", verified_function, theorem + " := " + current_proof)

        invalid_identifiers.update(extract_unknown_identifiers(
            errors, f"import Mathlib\n\n{verified_function}\n\n{composed}\n"))
        failed_rewrites.update(extract_failed_rewrites(verified_function, composed, errors))
        try_suggestions, apply_suggestions, tactic_states, loogle_suggestions = (
            get_diagnostic_suggestions(error_lines, mode="correctness"))
        print("Known invalid names:", sorted(invalid_identifiers))
        print("Failed direct rewrites:", sorted(failed_rewrites))
        print("Tactic states:", len(tactic_states), "Loogle entries:", len(loogle_suggestions))
        induction_diagnostic = correctness_induction_type_diagnostic(errors, current_proof)
        if induction_diagnostic:
            print("INDUCTION TYPE-ERROR DIAGNOSTIC:\n" + induction_diagnostic)
        split_diagnostic = correctness_split_let_diagnostic(errors)
        if split_diagnostic:
            print("NESTED LET/IF SPLIT DIAGNOSTIC:\n" + split_diagnostic)
        binder_diagnostic = correctness_strong_induction_binder_diagnostic(errors, current_proof)
        if binder_diagnostic:
            print("STRONG INDUCTION BINDER DIAGNOSTIC:\n" + binder_diagnostic)
        floor_diagnostic = correctness_floor_division_application_diagnostic(errors)
        if floor_diagnostic:
            print("INT.FDIV APPLICATION DIAGNOSTIC:\n" + floor_diagnostic)
        alias_diagnostic = correctness_midpoint_alias_diagnostic(errors, current_proof)
        if alias_diagnostic:
            print("MIDPOINT ALIAS DIAGNOSTIC:\n" + alias_diagnostic)

        prompt = build_correctness_repair_prompt(
            verified_function, theorem, current_proof, errors, tactic_states,
            try_suggestions, apply_suggestions, loogle_suggestions,
            invalid_identifiers, attempt, max_attempts, failed_rewrites,
            rejected_history)
        if PRINT_FULL_PROMPT:
            print("LLM PROMPT:\n", prompt)
        try:
            raw, stop_reason = ask_opus(prompt, system_override=CORRECTNESS_SYSTEM_PROMPT)
        except Exception as exc:
            print(f"Opus request failed: {type(exc).__name__}: {exc}")
            break
        candidate = clean_correctness_proof(raw)
        if checkpoint is not None:
            # Save exactly what the model returned, including rejected prose, so
            # formatting problems can be distinguished from Lean failures.
            (checkpoint / f"model_response_{attempt:02d}.txt").write_text(
                raw, encoding="utf-8")
        print("Model finish reason:", stop_reason)
        if candidate != raw.strip():
            print("MODEL RESPONSE NORMALIZED: recovered one fenced Lean proof")
        print("Candidate theorem proof:\n", candidate)
        if stop_reason not in {"end_turn", "stop_sequence", None}:
            rejected_history.append("Model response truncated")
            print("Rejected: truncated response")
            continue
        accepted, reason = correctness_proof_is_safe(
            candidate, current_proof, invalid_identifiers, failed_rewrites)
        if accepted and unchanged_failed_correctness_induction(current_proof, candidate, errors):
            accepted = False
            reason = (
                "Lean rejected the induction target as Int, but this candidate "
                "keeps the identical `Nat.strong_induction_on` induction line. "
                "Replace the induction setup with a Nat-typed target or a "
                "different valid induction scheme; do not merely revise the branches."
            )
        if not accepted:
            rejected_history.append(reason)
            print("Rejected:", reason)
            continue
        current_proof = candidate
        if checkpoint is not None:
            save_correctness_checkpoint(
                checkpoint, f"attempt_{attempt}.lean", verified_function, theorem, current_proof)

    # Always verify last generated candidate before reporting success/failure.
    if not success:
        correct, errors, _, _, _ = verify(
            "check.lean", verified_function, theorem + " := " + current_proof)
        success = correct
        print("Final Lean verification:", "SUCCESS" if correct else "FAILED")
        if errors:
            print("Final errors:", *(errors or []), sep="\n")
    if checkpoint is not None:
        final = save_correctness_checkpoint(
            checkpoint, "final.lean", verified_function, theorem, current_proof)
        (checkpoint / "final_proof.txt").write_text(current_proof + "\n", encoding="utf-8")
        info = {"success": success, "mode": "correctness", "attempt_limit": max_attempts,
                "fixed_theorem": theorem, "invalid_identifiers": sorted(invalid_identifiers),
                "failed_rewrites": sorted(failed_rewrites),
                "rejected_responses": rejected_history, "final_file": str(final)}
        (checkpoint / "run_info.json").write_text(
            json.dumps(info, indent=2) + "\n", encoding="utf-8")
        print("Final correctness checkpoint:", final)
    return success


def parse_args(argv: list[str] | None = None):
    parser = argparse.ArgumentParser(
        description="Lean4 termination repair: fresh 3-attempt run or resume "
                    "from an automatically generated check.lean checkpoint"
    )
    parser.add_argument("legacy_input", nargs="?", default=None,
                        help="Legacy positional argument (accepted for compatibility, not used)")
    parser.add_argument("--resume-from", type=Path, default=None,
                        help="Existing Lean checkpoint, e.g. runs/phase_a/final.lean")
    parser.add_argument("--max-attempts", type=int, default=MAX_ATTEMPTS,
                        help="Additional Opus attempts in THIS phase (default: 3)")
    parser.add_argument("--checkpoint-dir", type=Path, default=None,
                        help="Empty/new directory to save the initial, accepted, and final Lean proofs")
    parser.add_argument("--prior-run-info", type=Path, default=None,
                        help="Previous phase's run_info.json, to carry known invalid identifiers forward")
    return parser.parse_args(argv)


if __name__ == "__main__":
    args = parse_args()
    if args.legacy_input is not None:
        print(f"NOTE: legacy positional argument {args.legacy_input!r} is ignored; "
              "this experiment uses its fixed binary_search function.")
    starting_proof = load_checkpoint(args.resume_from) if args.resume_from else None
    prior_invalid = set()
    prior_failed_rewrites = set()
    if args.prior_run_info is not None:
        info = json.loads(args.prior_run_info.read_text(encoding="utf-8"))
        names = info.get("confirmed_invalid_identifiers", [])
        if not isinstance(names, list) or not all(isinstance(name, str) for name in names):
            raise ValueError("Invalid confirmed_invalid_identifiers list in prior run info")
        prior_invalid = set(names)
        tactics = info.get("failed_direct_rewrites", [])
        if not isinstance(tactics, list) or not all(isinstance(t, str) for t in tactics):
            raise ValueError("Invalid failed_direct_rewrites list in prior run info")
        prior_failed_rewrites = set(tactics)
    raise SystemExit(0 if main(starting_proof, args.max_attempts,
                               args.checkpoint_dir, prior_invalid,
                               prior_failed_rewrites) else 1)
