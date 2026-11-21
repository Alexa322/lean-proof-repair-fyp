"""Python -> Lean translation -> termination repair -> correctness-theorem repair.

Run this file with PyCharm's Run button. Keep it next to:
    proto.py, test.py, loogle_search.py

The successful test.py is reused as a library, not rewritten or bypassed.
The original fixed binary_search test remains the default if test.py is run alone.
"""

from __future__ import annotations

import ast
import os
import re
from datetime import datetime
from pathlib import Path
from uuid import uuid4

from dotenv import load_dotenv

import test as termination_pipeline


# ---------------- USER SETTINGS (edit here in PyCharm) ----------------
FUNCTION_TASK = (
    "Create ONE typed recursive Python function called sum_positive. "
    "It takes xs: list[int] and returns int: the exact sum of the strictly "
    "positive numbers in xs (ignore zero and negative numbers). "
    "Use direct recursion, a base case for the empty list, and a smaller list "
    "on each recursive call. Do not use a loop or nested functions."
)
MAX_REPAIR_ATTEMPTS = 6
MAX_CORRECTNESS_REPAIR_ATTEMPTS = 6
MAX_PYTHON_GENERATION_ATTEMPTS = 3  # Retry rejected Python candidates, not proof attempts.
MAX_THEOREM_GENERATION_ATTEMPTS = 3  # Only malformed theorem headers cause a retry.
MAX_INITIAL_CORRECTNESS_PROOF_ATTEMPTS = 3  # Only malformed initial proofs cause a retry.
RUN_CORRECTNESS_STAGE = True   # False: stop after verified termination.

# Model-driven experiment. Both generation stages call the configured API.
# Switch BOTH back to "file" to rerun the known-good count_equal regression.
PYTHON_INPUT_MODE = "opus"        # file | opus
THEOREM_INPUT_MODE = "opus"       # file | opus
PYTHON_INPUT_FILE = "sample_count_equal.py"
THEOREM_INPUT_FILE = "sample_count_equal_theorem.txt"
ALLOW_OPUS_REPAIR = False         # Only controls proof/termination REPAIR.
# "opus" INPUT modes use paid generation calls regardless of this repair flag.
# A first run should keep the repair flag False, to isolate compiler-first behavior.

PREFER_FUNCTIONAL_INDUCTION = True  # Lean-check a generic scaffold before asking Opus for a proof.
MAX_MODEL_TOKENS = 32000
MODEL = os.getenv("ANTHROPIC_MODEL", "claude-opus-5-5")
OPUS_CALL_COUNT = 0  # Counts direct ask_opus requests in THIS process only.

PARSER_DIR = Path(__file__).resolve().parent
RUNS_DIR = PARSER_DIR / "runs" / "full_pipeline"

RULES = """
Follow these rules strictly:
- Output exactly one top-level Python function and nothing else.
- Never define a function inside another function (no nested def or helper def).
- Use type annotations for every parameter and for the return type.
- Allowed types: int, bool, list[int], list[bool], int | None.
- Allowed operators: +, -, *, >, <, >=, <=, ==, !=, //.
- Only use simple variable assignments.
- Use explicit multiline if/else statements for all branching.
- Every if statement must have an explicit else branch.
- Never use inline conditional expressions (a if condition else b).
- For recursive list functions, use:
    if len(xs) == 0:
        return BASE_CASE
    else:
        return RECURSIVE_EXPRESSION
- Recursive calls on lists must use xs[1:len(xs)].
- Access xs[0] only inside a branch where xs is nonempty.
- Only len() is permitted as a built-in function.
- List indexes and slice bounds must be non-negative.
- Slices must have both lower and upper bounds.
- Do not use for or while loops. Use recursion if iteration is required.
- Recursive functions need a clear base case and decreasing recursion.
- Do not use imports, classes, dictionaries, sets, tuples, exceptions,
  lambdas, comprehensions, generators, or default arguments.
- The function must always terminate.
""".strip()


def banner(title: str) -> None:
    print("\n" + "=" * 70)
    print(title)
    print("=" * 70)


def extract_code(message: str, language: str | None = None) -> str:
    """Extract a single fenced code block when present, otherwise raw text."""
    text = (message or "").strip()
    fences = re.findall(r"```(?:[a-zA-Z0-9_+-]+)?\s*\n?(.*?)```", text, flags=re.S)
    if fences:
        if len(fences) != 1:
            raise ValueError(f"Expected one {language or 'code'} block; received {len(fences)}")
        text = fences[0].strip()
    return text


def validate_generated_python(code: str) -> None:
    """Basic structural checks; translator still owns language support."""
    tree = ast.parse(code)
    if len(tree.body) != 1 or not isinstance(tree.body[0], ast.FunctionDef):
        raise ValueError("Python generator must return exactly one function")
    definition = tree.body[0]
    if not definition.args.args or definition.returns is None:
        raise ValueError("Generated Python is missing parameter/return annotations")
    if any(arg.annotation is None for arg in definition.args.args):
        raise ValueError("Generated Python is missing a parameter annotation")
    if definition.args.defaults or definition.args.kw_defaults and any(x is not None for x in definition.args.kw_defaults):
        raise ValueError("Generated Python includes a default argument")
    forbidden = (ast.For, ast.AsyncFor, ast.While, ast.Import, ast.ImportFrom,
                 ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda,
                 ast.Dict, ast.Set, ast.Tuple, ast.ListComp, ast.SetComp, ast.DictComp,
                 ast.GeneratorExp, ast.Try, ast.With, ast.AsyncWith, ast.Raise)
    for node in ast.walk(definition):
        if node is definition:
            continue
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            raise ValueError("Nested function definitions are not supported; use one top-level function and direct recursion")
        if isinstance(node, forbidden):
            raise ValueError(f"Generated Python uses unsupported syntax: {type(node).__name__}")


def ask_opus(prompt: str, *, system: str, max_tokens: int = MAX_MODEL_TOKENS) -> str:
    """Use the Anthropic Messages API, not OpenAI's .choices response shape."""
    from anthropic import Anthropic

    api_token = os.getenv("ANTHROPIC_AUTH_TOKEN")
    if not api_token:
        raise RuntimeError("Missing ANTHROPIC_AUTH_TOKEN in .env")
    kwargs = {"auth_token": api_token}
    if os.getenv("ANTHROPIC_BASE_URL"):
        kwargs["base_url"] = os.environ["ANTHROPIC_BASE_URL"]
    client = Anthropic(**kwargs)
    global OPUS_CALL_COUNT
    OPUS_CALL_COUNT += 1
    with client.messages.stream(
        model=os.getenv("ANTHROPIC_MODEL", MODEL),
        max_tokens=max_tokens,
        system=system,
        messages=[{"role": "user", "content": prompt}],
    ) as stream:
        for _ in stream.text_stream:
            pass
        response = stream.get_final_message()
    if response.stop_reason not in {"end_turn", "stop_sequence", None}:
        raise RuntimeError(f"Opus response was truncated: {response.stop_reason}")
    content = "".join(block.text for block in response.content if block.type == "text")
    if not content.strip():
        raise RuntimeError("Opus returned no text")
    return content.strip()


def generate_valid_python(run_folder: Path) -> str:
    """Regenerate candidates rejected by the restricted-Python validator.

    Rejected candidates are saved for debugging, but only a validated candidate
    is sent to the translator. This does not change termination/correctness repair.
    """
    previous_failure = ""
    for attempt in range(1, MAX_PYTHON_GENERATION_ATTEMPTS + 1):
        prompt = (
            "Generate Python source for the following task. Use the restricted "
            "Python subset from the system rules. Favor simple list-head/tail "
            "recursion: a base case `if len(xs) == 0`, then `xs[0]` and "
            "`xs[1:len(xs)]` on smaller recursive calls, whenever a list is "
            "involved. Do not use `sum`, `filter`, or comprehensions. "
            "Do NOT copy a proof or Lean code.\n\nTask: " + FUNCTION_TASK
        )
        if previous_failure:
            prompt += (
                "\n\nYour previous Python candidate failed validation: "
                + previous_failure
                + "\nGenerate a NEW candidate satisfying the original rules. "
                  "Use exactly one top-level def; no nested functions, helpers, "
                  "closures, classes, or extra definitions. "
                  "Keep all recursion in that single function."
            )
        raw = ask_opus(prompt, system=RULES, max_tokens=min(MAX_MODEL_TOKENS, 1800))
        (run_folder / f"python_candidate_{attempt:02d}.txt").write_text(
            raw + "\n", encoding="utf-8")
        try:
            candidate = extract_code(raw, "Python")
            validate_generated_python(candidate)
        except (SyntaxError, ValueError) as exc:
            previous_failure = f"{type(exc).__name__}: {exc}"
            print(f"Python candidate {attempt}/{MAX_PYTHON_GENERATION_ATTEMPTS} "
                  f"rejected: {previous_failure}")
            continue
        print(f"Python candidate {attempt}/{MAX_PYTHON_GENERATION_ATTEMPTS} accepted")
        return candidate

    raise ValueError(
        "All Python generation attempts failed validation. "
        f"Last rejection: {previous_failure}. "
        f"See python_candidate_*.txt in {run_folder}"
    )


def split_translated_lean(raw_translation: str) -> tuple[str, str]:
    """Split generated function from optional existing termination proof."""
    source = extract_code(raw_translation, "Lean")
    source = re.sub(r"(?m)^\s*import\s+Mathlib\s*$\n?", "", source).strip()
    if not re.match(r"^(?:def|noncomputable\s+def)\s+", source):
        raise ValueError("Translation must begin with one Lean `def` declaration")
    if re.search(r"\b(?:axiom|sorry|admit|unsafe|partial)\b", source) or re.search(
        r"(?m)^\s*(?:theorem|lemma)\b", source
    ):
        raise ValueError("Translation contains an unsupported/unsafe declaration")
    match = re.search(r"(?m)^termination_by\b", source)
    if not match:
        return source, ""
    function = source[:match.start()].strip()
    proof = source[match.start():].strip()
    if not re.search(r"(?m)^decreasing_by\b", proof):
        raise ValueError("Translated termination_by lacks decreasing_by")
    return function, proof


def generated_seed_prompt(lean_function: str, errors: list[str]) -> str:
    return f"""Generate an INITIAL Lean4 termination proof for this translated recursive function.

Rules:
- Do not change any character of the function definition or its recursive calls.
- Return ONLY a complete Lean4 `termination_by` and `decreasing_by` block.
- No sorry, admit, partial, axiom, or additional definitions.
- This is a FIRST CANDIDATE, not a confirmed proof. Lean will check it and
  provide compiler errors to an independent iterative proof-repair system.
- Do not use theorem names unless you are confident they exist; prefer standard tactics.
- Use Lean4's current `termination_by <measure>` syntax; do not prefix the function name.
- Prefer a well-founded Nat-valued measure of remaining recursive work over a
  raw Int expression whose `sizeOf` can obscure the actual decreasing quantity.
- Check that the measure decreases on each recursive branch and handles empty
  cases, inclusive bounds, and negative integer arguments when applicable.
- Every `have` assertion must follow from the branch hypotheses; if an
  assertion is not derivable (such as an unjustified nonnegativity condition),
  change the proof strategy instead of repeating `omega`.
- The translated function uses its exact operators (including `.fdiv` where
  present). Do not silently replace floor division by a different expression
  or assume `rfl` proves an equality between non-definitionally equal terms.
- The function is already translated; do NOT translate it again.

Lean definition:
{lean_function}

Initial compiler feedback (without a termination proof):
""" + "\n".join(errors or ["None"])


def initial_lean_has_nontermination_errors(errors: list[str]) -> bool:
    """Detect clearly unrelated translation failures before paid proof repair."""
    hard_errors = (
        "unexpected token", "unknown constant", "unknown identifier",
        "application type mismatch", "failed to synthesize", "invalid field notation",
        "type mismatch", "unknown namespace", "invalid syntax",
        "unknown tactic", "unexpected identifier", "duplicate declaration",
    )
    return any(any(term in error.lower() for term in hard_errors) for error in errors)


def run_termination_stage(lean_function: str, seed_proof: str, run_folder: Path) -> tuple[bool, str]:
    """Reuse the actual test.py iterative repair engine for this translated function."""
    checkpoint = run_folder / "termination_checkpoints"
    ok = termination_pipeline.main(
        initial_proof=seed_proof,
        max_attempts=MAX_REPAIR_ATTEMPTS,
        checkpoint_dir=checkpoint,
        target_function=lean_function,
    )
    final_lean = (checkpoint / "final.lean").read_text(encoding="utf-8")
    return ok, final_lean


def normalize_theorem_header(raw_response: str) -> tuple[str, bool]:
    """Accept a theorem *header*, optionally dropping an unsolicited `:= by` proof.

    A generated proof attached to a theorem is NEVER reused as a verified proof.
    It is discarded, and a separate `by` proof is requested and checked by Lean.
    Other `:=` uses are not automatically stripped because they can change meaning.
    """
    theorem = extract_code(raw_response, "theorem").strip().rstrip(";")
    proof_was_discarded = False
    # Opus often writes a complete theorem despite header-only instructions.
    # Strip only the unambiguous Lean proof introducer, NOT arbitrary `:=` text.
    proof_intro = re.search(r"\s+:=\s*by\b", theorem)
    if proof_intro and ":=" not in theorem[:proof_intro.start()]:
        theorem = theorem[:proof_intro.start()].rstrip()
        proof_was_discarded = True

    if not re.match(r"^theorem\s+[A-Za-z_][\w.']*\b", theorem):
        raise ValueError("Theorem response did not start with one named `theorem`")
    if ":=" in theorem:
        raise ValueError("Theorem header contains `:=` outside a trailing `:= by` proof")
    if re.search(r"\b(?:sorry|admit|sorryAx|axiom|unsafe|partial)\b", theorem):
        raise ValueError("Theorem header includes unsafe or unproved content")
    if len(re.findall(r"(?m)^\s*theorem\s+", theorem)) != 1:
        raise ValueError("Expected exactly one theorem declaration")
    if re.search(r"(?m)^\s*(?:by|def|lemma|example|import|namespace|section|end|set_option|#eval|#check)\b", theorem):
        raise ValueError("Theorem header includes a separate Lean command or proof")
    if not re.search(r":\s*\S", theorem):
        raise ValueError("Theorem header has no proposition following `:`")
    if not theorem.strip():
        raise ValueError("Empty theorem header")
    return theorem, proof_was_discarded


def reject_obviously_vacuous_theorem(theorem: str) -> str | None:
    """Conservative format/quality screen, NOT a semantic correctness proof.

    It deliberately only rejects clear trivialities; Lean and a human must
    still check all other propositions for meaningfulness.
    """
    body = theorem.rsplit(":", 1)[-1].strip()
    if body in {"True", "False"} or re.fullmatch(r"\(?\s*True\s*\)?", body):
        return "Trivial True/False proposition; specify the function's behavior"
    equality = re.fullmatch(r"(.+?)\s*=\s*(.+)", body, re.S)
    if equality and equality.group(1).strip() == equality.group(2).strip():
        return "Reflexive equality x = x does not specify function behavior"
    return None


def generate_correctness_theorem(verified_lean: str,
                                 run_folder: Path | None = None,
                                 python_source: str | None = None) -> tuple[str, str]:
    """Generate a fixed statement and a separately generated initial proof.

    Invalid model output is saved and retried without recompiling termination.
    The theorem is NEVER changed during the subsequent Lean repair loop.
    """
    theorem_prompt = f"""Write ONE mathematically meaningful correctness theorem
for the following Lean4 function. Include necessary preconditions (e.g. sortedness
for binary search); do not assert an unjustified result.

Rules:
- Do not change the function, or its termination proof.
- Output ONLY a Lean4 `theorem name ... : proposition` declaration header.
- Do NOT include `:= by`, a proof, another declaration, or markdown.
- The theorem should express intended behavior, not just restate implementation.
- Prioritize an EXACT functional specification (e.g. equality to a List.filter,
  List.sum, or List.count-based mathematical reference), not merely a bound
  on the return value. Do not claim Python/Lean semantic equivalence has been
  formally proved by a theorem about the Lean function alone.
- Avoid trivial specifications (True, x = x), false assumptions, and claims
  with impossible preconditions. Do not use any extra axioms or declarations.
- For a search function, specify soundness of returned hits AND, when justified
  by the preconditions, completeness (a target present in the searched sorted
  interval must not be reported absent). A proposition that allows a function
  returning -1 for every input is NOT a full search-correctness specification.
- Do not invent unsatisfiable preconditions to make a false theorem provable.
- Return one complete theorem header, and STOP immediately after its proposition.
- If the function requires index-range hypotheses or sortedness, state them.

Original user task:
{FUNCTION_TASK}

Original generated Python (use only to identify intended behavior, not as
an assumption in the formal theorem):
{python_source or '(not provided)'}

Lean function (termination already verified):
{verified_lean}
"""
    last_error = ""
    theorem = ""
    for attempt in range(1, MAX_THEOREM_GENERATION_ATTEMPTS + 1):
        prompt = theorem_prompt
        if last_error:
            prompt += ("\nYour previous response was rejected: " + last_error +
                       "\nRegenerate exactly one theorem HEADER. Do not include a proof.\n")
        raw = ask_opus(
            prompt,
            system="You are an expert Lean4 theorem specification writer. Return only one theorem header.",
            max_tokens=min(MAX_MODEL_TOKENS, 3500),
        )
        if run_folder is not None:
            (run_folder / f"theorem_candidate_{attempt:02d}.txt").write_text(
                raw + "\n", encoding="utf-8")
        try:
            theorem, dropped = normalize_theorem_header(raw)
        except ValueError as exc:
            last_error = str(exc)
            if run_folder is not None:
                (run_folder / f"theorem_candidate_{attempt:02d}_rejected.txt").write_text(
                    last_error + "\n", encoding="utf-8")
            print(f"Theorem candidate {attempt}/{MAX_THEOREM_GENERATION_ATTEMPTS} "
                  f"rejected: {last_error}")
            continue
        if dropped:
            print("Theorem generator included an unsolicited `:= by` proof; "
                  "discarded it and retained only the theorem header.")
        triviality = reject_obviously_vacuous_theorem(theorem)
        if triviality:
            last_error = triviality
            print(f"Theorem candidate {attempt}/{MAX_THEOREM_GENERATION_ATTEMPTS} "
                  f"rejected: {last_error}")
            continue
        break
    else:
        raise ValueError(
            "All theorem-header candidates were rejected. Last error: " +
            last_error + ". Inspect theorem_candidate_*.txt in the run folder."
        )

    # NEW: Start with the function's actual recursion scheme whenever Lean
    # confirms that `fun_induction` exposes cases. This removes the fragile
    # manual Nat/Int measure induction and saves an initial Opus proof request.
    # This is NOT a canned binary-search proof; the function signature is
    # inspected and Lean independently validates the generated tactic.
    if PREFER_FUNCTIONAL_INDUCTION:
        seed = termination_pipeline.build_functional_induction_seed(verified_lean)
        if seed is not None:
            checked, diagnostics, _, _, _ = compile_correctness(verified_lean, theorem, seed)
            classification = termination_pipeline.classify_functional_induction_result(
                checked, diagnostics)
            if run_folder is not None:
                (run_folder / "functional_induction_seed.lean.txt").write_text(
                    theorem + " := " + seed + "\n", encoding="utf-8")
                (run_folder / "functional_induction_diagnostics.txt").write_text(
                    "\n".join(diagnostics) + "\n", encoding="utf-8")
            print("FUNCTIONAL INDUCTION PREFLIGHT:", classification)
            if classification in {"cases", "verified"}:
                print("Lean accepted the recursion scheme; correctness cases "
                      "still require a proof unless verification succeeded.")
                return theorem, seed
            if any("Lean command failed" in e or "Lean timed out" in e for e in diagnostics):
                raise RuntimeError("Lean unavailable during functional-induction "
                                   "preflight; not making paid Opus calls.")
            print("Functional induction was not accepted; falling back to "
                  "the original Opus proof-generation path.")
        else:
            print("Function signature is not supported by the safe "
                  "functional-induction parser; using original proof generation.")

    proof_prompt = f"""Produce a complete Lean4 proof of this correctness theorem.

Return ONLY a proof starting with `by`, followed by tactics or term reasoning.
Do not modify the theorem statement or function; no sorry/admit/axiom/partial.
Prefer `fun_induction function_name explicit_args` to follow the verified
function's recursion directly when supported. Solve its generated cases, using
Lean's actual recursive hypotheses; do not invent a second interval measure.
If you use `Nat.strong_induction_on`, its induction target MUST have type Nat;
integer expressions such as `right - left + 1` are Int and cannot be used
as-is. Use a genuinely Nat-valued measure, correctly generalized, or another
valid induction principle. Focus on establishing the induction framework
before expanding a long proof with branch tactics.

Verified Lean function and termination proof:
{verified_lean}

Theorem statement:
{theorem}
"""
    last_error = ""
    for attempt in range(1, MAX_INITIAL_CORRECTNESS_PROOF_ATTEMPTS + 1):
        prompt = proof_prompt
        if last_error:
            prompt += ("\nPrevious proof format was rejected: " + last_error +
                       "\nReturn a new standalone `by` proof without declarations.\n")
        raw = ask_opus(
            prompt,
            system="You are an expert Lean4 proof engineer. Return only a complete `by` proof."
        )
        if run_folder is not None:
            (run_folder / f"correctness_proof_candidate_{attempt:02d}.txt").write_text(
                raw + "\n", encoding="utf-8")
        proof = termination_pipeline.clean_correctness_proof(raw)
        safe, reason = termination_pipeline.correctness_proof_is_safe(proof, "", set())
        if safe:
            return theorem, proof
        last_error = reason
        if run_folder is not None:
            (run_folder / f"correctness_proof_candidate_{attempt:02d}_rejected.txt").write_text(
                last_error + "\n", encoding="utf-8")
        print(f"Correctness proof candidate {attempt}/{MAX_INITIAL_CORRECTNESS_PROOF_ATTEMPTS} "
              f"rejected: {last_error}")
    raise ValueError(
        "All initial correctness proofs were rejected. Last error: " +
        last_error + ". Inspect correctness_proof_candidate_*.txt in the run folder."
    )


def compile_correctness(verified_lean: str, theorem: str, proof: str):
    """Use pinned Lean compiler rather than trusting the LLM or its own claims."""
    content = verified_lean.strip()
    if content.startswith("import Mathlib"):
        content = content[len("import Mathlib"):].strip()
    return termination_pipeline.verify(
        "correctness_check.lean", content,
        theorem + " := " + proof,
    )


def run_correctness_repair_stage(verified_lean: str, theorem: str,
                                 initial_proof: str, run_folder: Path) -> tuple[bool, str]:
    """Reuse the same test.py engine for theorem-proof repair only.

    The verified function and theorem header stay fixed throughout. Final
    compiled Lean is retrieved from the engine's immutable checkpoints.
    """
    checkpoint = run_folder / "correctness_checkpoints"
    ok = termination_pipeline.repair_correctness(
        verified_lean=verified_lean,
        theorem_statement=theorem,
        initial_proof=initial_proof,
        max_attempts=MAX_CORRECTNESS_REPAIR_ATTEMPTS,
        checkpoint_dir=checkpoint,
    )
    return ok, (checkpoint / "final.lean").read_text(encoding="utf-8")


def _input_file(filename: str) -> Path:
    """Only read explicitly configured local input files; no source execution."""
    path = Path(filename).expanduser()
    if not path.is_absolute():
        path = PARSER_DIR / path
    if not path.is_file():
        raise FileNotFoundError(f"Input file missing: {path}")
    return path


def load_python_source(run_folder: Path) -> str:
    if PYTHON_INPUT_MODE == "file":
        source_path = _input_file(PYTHON_INPUT_FILE)
        source = source_path.read_text(encoding="utf-8").strip()
        validate_generated_python(source)
        (run_folder / "python_source_path.txt").write_text(str(source_path) + "\n", encoding="utf-8")
        print("Python source file:", source_path)
        return source
    if PYTHON_INPUT_MODE == "opus":
        return generate_valid_python(run_folder)
    raise ValueError(f"Unsupported PYTHON_INPUT_MODE: {PYTHON_INPUT_MODE}")


def load_theorem_statement(verified_lean: str, run_folder: Path,
                           python_source: str | None = None) -> tuple[str, str]:
    """Return (theorem header, first proof skeleton); never prewrite a proof."""
    if THEOREM_INPUT_MODE == "file":
        theorem_path = _input_file(THEOREM_INPUT_FILE)
        theorem, discarded = normalize_theorem_header(theorem_path.read_text(encoding="utf-8"))
        if discarded:
            raise ValueError("Theorem input must contain a header only, not a proof")
        seed = termination_pipeline.build_functional_induction_seed(verified_lean)
        if seed is None:
            seed = "by\n  simp"
        (run_folder / "theorem_source_path.txt").write_text(str(theorem_path) + "\n", encoding="utf-8")
        print("Theorem source file:", theorem_path)
        return theorem, seed
    if THEOREM_INPUT_MODE == "opus":
        return generate_correctness_theorem(verified_lean, run_folder, python_source)
    raise ValueError(f"Unsupported THEOREM_INPUT_MODE: {THEOREM_INPUT_MODE}")


def _lean_check(function: str, proof: str = "") -> tuple[bool, list[str]]:
    """Compile in the real Lean project using a unique temporary filename."""
    check_name = "full_pipeline_e2e_" + uuid4().hex[:14] + ".lean"
    try:
        ok, errors, *_ = termination_pipeline.verify(check_name, function, proof)
        return bool(ok), list(errors)
    finally:
        (termination_pipeline.LEAN_PROJECT / check_name).unlink(missing_ok=True)


def _save_stage_report(run_folder: Path, record: dict) -> None:
    import json
    (run_folder / "pipeline_report.json").write_text(
        json.dumps(record, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def run_file_pipeline() -> bool:
    """One compiler-first pipeline for file and Opus-generated inputs.

    Source/theorem provenance is always explicit. Real Lean verifies results;
    generating an intended theorem does not establish Python/Lean equivalence.
    """
    import contextlib
    import io

    load_dotenv(PARSER_DIR / ".env")
    os.chdir(PARSER_DIR)
    mode_suffix = f"_{PYTHON_INPUT_MODE}_python_{THEOREM_INPUT_MODE}_theorem_"
    run_folder = RUNS_DIR / (datetime.now().strftime("%Y%m%d_%H%M%S") +
                             mode_suffix + uuid4().hex[:7])
    model_request_start = OPUS_CALL_COUNT
    run_folder.mkdir(parents=True, exist_ok=False)
    report = {"run_dir": str(run_folder), "python_input_mode": PYTHON_INPUT_MODE,
              "theorem_input_mode": THEOREM_INPUT_MODE,
              "opus_fallback_enabled": bool(ALLOW_OPUS_REPAIR),
              "translation_verified": False, "theorem_verified": False,
              "complete": False, "stages": {}, "opus_requests": 0,
              "python_lean_equivalence_verified": False,
              "specification_human_review_required": THEOREM_INPUT_MODE == "opus",
              "function_task": FUNCTION_TASK if PYTHON_INPUT_MODE == "opus" else None,
              "model": os.getenv("ANTHROPIC_MODEL", MODEL) if "opus" in (PYTHON_INPUT_MODE, THEOREM_INPUT_MODE) else None}
    print("FULL PYTHON -> LEAN -> CORRECTNESS PIPELINE")
    print("Run folder:", run_folder)
    print("Python input mode:", PYTHON_INPUT_MODE)
    print("Theorem input mode:", THEOREM_INPUT_MODE)
    print("Opus proof-repair fallback enabled:", ALLOW_OPUS_REPAIR)
    if "opus" in (PYTHON_INPUT_MODE, THEOREM_INPUT_MODE):
        print("Paid model generation is ON; repair fallback is independently controlled.")
    try:
        # 1. Input and AST validation; input mode is recorded for audit.
        banner("STEP 1 — INPUT PYTHON AND VALIDATE")
        source = load_python_source(run_folder)
        validate_generated_python(source)
        (run_folder / "source_python.py").write_text(source + "\n", encoding="utf-8")
        report["stages"]["python_validation"] = {
            "passed": True, "source": PYTHON_INPUT_MODE}
        print(source)

        # 2. The same proto.translate as the real project, unmodified source.
        banner("STEP 2 — TRANSLATE WITH proto.py")
        from proto import translate
        stdout = io.StringIO()
        with contextlib.redirect_stdout(stdout):
            translated = translate(source)
        (run_folder / "translator_stdout.txt").write_text(stdout.getvalue(), encoding="utf-8")
        lean_function, term = split_translated_lean(translated)
        (run_folder / "translated.lean").write_text(
            "import Mathlib\n\n" + lean_function + ("\n\n" + term if term else "") + "\n",
            encoding="utf-8")
        report["stages"]["translation"] = {"passed": True, "lean_function": lean_function,
                                           "termination_block": term}
        print(lean_function)

        # 3. Compiler verification is authoritative for function/termination.
        banner("STEP 3 — VERIFY GENERATED LEAN FUNCTION AND TERMINATION")
        function_ok, fn_errors = _lean_check(lean_function, term)
        report["stages"]["function_and_termination"] = {
            "lean_verified": function_ok, "errors": fn_errors[:10]}
        report["translation_verified"] = function_ok
        (run_folder / "function_errors.json").write_text(
            __import__("json").dumps(fn_errors, indent=2) + "\n", encoding="utf-8")
        print("LEAN VERIFIED FUNCTION:", function_ok)
        if not function_ok:
            print("\n".join(fn_errors[:6]))
            if not ALLOW_OPUS_REPAIR:
                print("STOP: translated function is not verified. No Opus requests.")
                return False
            if not term and initial_lean_has_nontermination_errors(fn_errors):
                print("STOP: translation has nontermination-independent Lean errors.")
                return False
            seed = term
            if not seed:
                raw = ask_opus(generated_seed_prompt(lean_function, fn_errors),
                               system=termination_pipeline.system_prompt)
                report["opus_requests"] += 1
                seed = termination_pipeline.clean_termination_proof(raw)
            function_ok, verified_source = run_termination_stage(lean_function, seed, run_folder)
            report["translation_verified"] = function_ok
            report["stages"]["termination_repair"] = {"lean_verified": function_ok}
            if not function_ok:
                return False
            lean_function = re.sub(r"^\s*import\s+Mathlib\s*\n", "", verified_source, count=1).strip()
        (run_folder / "verified_function.lean").write_text(
            "import Mathlib\n\n" + lean_function + "\n", encoding="utf-8")

        # 4. A *specified* theorem, not a canned proof. Immutable after this.
        banner("STEP 4 — LOAD OR GENERATE CORRECTNESS SPECIFICATION")
        theorem, seed = load_theorem_statement(lean_function, run_folder, source)
        function_signature = termination_pipeline.infer_lean_function_call(lean_function)
        if function_signature is not None:
            function_name = function_signature[0]
            if re.search(r"\b" + re.escape(function_name) + r"\b", theorem) is None:
                raise ValueError(f"Theorem does not mention {function_name}; refusing vacuous benchmark")
        (run_folder / "generated_theorem.txt").write_text(theorem + "\n", encoding="utf-8")
        (run_folder / "initial_proof_seed.txt").write_text(seed + "\n", encoding="utf-8")
        report["stages"]["theorem"] = {"header": theorem, "source": THEOREM_INPUT_MODE}
        report["stages"]["specification_review"] = {
            "human_review_required": THEOREM_INPUT_MODE == "opus",
            "compiler_checks_only_proposition": True,
            "python_lean_semantic_equivalence_not_proved": True,
        }
        print(theorem)
        if THEOREM_INPUT_MODE == "opus":
            print("SPECIFICATION REVIEW: human review required to confirm "
                  "the statement captures intended Python behavior.")

        # 5. Check generic, function-dependent tactics in test.py first.
        banner("STEP 5 — COMPILER-FIRST AUTOMATIC PROOF SEARCH")
        initial_ok, initial_errors = _lean_check(lean_function, theorem + " := " + seed)
        report["stages"]["functional_induction"] = {
            "classification": termination_pipeline.classify_functional_induction_result(
                initial_ok, initial_errors), "errors": initial_errors[:6]}
        proof, attempts = termination_pipeline.try_generic_correctness_proofs(lean_function, theorem)
        report["stages"]["generic_proof_search"] = {
            "candidate_count": len(attempts), "attempts": attempts,
            "lean_verified": proof is not None}
        print("FUNCTIONAL INDUCTION:", report["stages"]["functional_induction"]["classification"])
        print("GENERIC CANDIDATES:", len(attempts))
        print("GENERIC LEAN VERIFIED:", proof is not None)

        if proof is None and ALLOW_OPUS_REPAIR:
            banner("STEP 6 — OPTIONAL CORRECTNESS PROOF REPAIR")
            checkdir = run_folder / "correctness_checkpoints"
            proof_ok = termination_pipeline.repair_correctness(
                verified_lean=lean_function, theorem_statement=theorem,
                initial_proof=seed, max_attempts=MAX_CORRECTNESS_REPAIR_ATTEMPTS,
                checkpoint_dir=checkdir)
            report["stages"]["opus_repair"] = {
                "attempted": True, "verified": bool(proof_ok),
                "checkpoint": str(checkdir)}
            if proof_ok:
                proof = (checkdir / "final_proof.txt").read_text(encoding="utf-8").strip()
            # Exact Opus request count is unavailable from the older repair
            # engine, so do not present a fabricated number for this mode.
            report["opus_requests"] = None
        elif proof is None:
            print("No generic proof verified; Opus fallback OFF.")

        if proof is not None:
            # Independent final Lean verification; never trust a cached flag.
            full = theorem + " := " + proof
            final_ok, final_errors = _lean_check(lean_function, full)
            report["stages"]["final_recheck"] = {
                "lean_verified": final_ok, "errors": final_errors[:10]}
            if final_ok:
                verified_path = run_folder / "VERIFIED_FULL_PIPELINE.lean"
                verified_path.write_text("import Mathlib\n\n" + lean_function +
                                         "\n\n" + full + "\n", encoding="utf-8")
                report["verified_artifact"] = str(verified_path)
                report["theorem_verified"] = True
                report["complete"] = True
                print("FINAL FULL PIPELINE LEAN VERIFIED:", True)
                print("Verified output:", verified_path)
                return True
            print("FINAL RECHECK FAILED:", final_errors[:6])
        return False
    except Exception as exc:
        report["exception"] = f"{type(exc).__name__}: {exc}"
        print("PIPELINE ERROR:", report["exception"])
        raise
    finally:
        if report.get("opus_requests") is not None:
            report["opus_requests"] = OPUS_CALL_COUNT - model_request_start
        _save_stage_report(run_folder, report)
        print("Opus requests (direct pipeline calls):", report["opus_requests"])
        print("PIPELINE REPORT:", run_folder / "pipeline_report.json")


def main() -> bool:
    """Use the SAME audited compiler-first path for all input combinations.

    Previously the opus/opus path skipped generic tactic search and reporting.
    Keep file/file as a regression mode, without any Opus API usage.
    """
    return run_file_pipeline()


def run_correctness_stage(verified_file: str, run_folder: Path) -> bool:
    """Correctness-only stage shared by normal execution and resume mode."""
    banner("STEP 6 — GENERATE CORRECTNESS THEOREM AND PROOF (EXPERIMENTAL)")
    theorem, proof = generate_correctness_theorem(verified_file, run_folder)
    (run_folder / "generated_theorem.txt").write_text(theorem + "\n", encoding="utf-8")
    (run_folder / "generated_correctness_proof.txt").write_text(proof + "\n", encoding="utf-8")
    print("Theorem:\n", theorem)
    print("Proof:\n", proof)

    banner("STEP 7 — VERIFY CORRECTNESS THEOREM IN LEAN")
    correct, errors, _, _, _ = compile_correctness(verified_file, theorem, proof)
    initial_check = verified_file.rstrip() + "\n\n" + theorem + " := " + proof + "\n"
    (run_folder / "initial_correctness_check.lean").write_text(
        initial_check, encoding="utf-8")
    print("Initial theorem proof verified:", correct)
    print("\n".join(errors) if errors else "No compiler errors")
    if correct:
        final_source = initial_check
    else:
        if any("Lean command failed" in e or "Lean timed out" in e for e in errors):
            print("STOP: Lean unavailable. Theorem repair was not started.")
            return False
        banner("STEP 8 — REPAIR THEOREM PROOF (LEAN -> LOOGLE -> OPUS)")
        correct, final_source = run_correctness_repair_stage(
            verified_file, theorem, proof, run_folder)
    (run_folder / "correctness_check.lean").write_text(
        final_source, encoding="utf-8")
    print("Final correctness theorem verified by Lean:", correct)
    print("Saved:", run_folder / "correctness_check.lean")
    if not correct:
        print("Theorem proof did not compile. The theorem statement was NOT modified.")
    print("NOTE: A compiler-accepted theorem proves its formal proposition only.")
    print("The theorem still requires independent review for meaningful correctness specifications.")
    return correct


def resume_correctness_from_verified(verified_path: Path) -> bool:
    """Resume at Step 6, using the saved function from an earlier verified run.

    The function is rechecked by the pinned Lean compiler before any model call.
    No Python generation, translation, or termination-proof repair is repeated.
    """
    load_dotenv(PARSER_DIR / ".env")
    os.chdir(PARSER_DIR)
    verified_path = Path(verified_path).expanduser().resolve()
    if not verified_path.is_file():
        print("STOP: Verified Lean file does not exist:", verified_path)
        return False
    verified_file = verified_path.read_text(encoding="utf-8")
    if not re.search(r"(?m)^\s*(?:noncomputable\s+)?def\s+", verified_file):
        print("STOP: Expected a saved Lean `def` in:", verified_path)
        return False

    banner("RESUME — RECHECK THE PREVIOUSLY VERIFIED LEAN FUNCTION")
    # verify() writes its own import Mathlib; don't duplicate it.
    source = re.sub(r"^\s*import\s+Mathlib\s*\n", "", verified_file, count=1).strip()
    valid, errors, _, _, _ = termination_pipeline.verify(
        "resume_verified_function_check.lean", source, "")
    print("Saved function still compiles:", valid)
    if not valid:
        print("\n".join(errors) if errors else "No compiler details")
        print("STOP: Resume source did not pass the compiler preflight. No Opus calls made.")
        return False

    run_folder = RUNS_DIR / (datetime.now().strftime("%Y%m%d_%H%M%S") +
                             "_correctness_resume_" + uuid4().hex[:6])
    run_folder.mkdir(parents=True, exist_ok=False)
    (run_folder / "verified_function.lean").write_text(verified_file, encoding="utf-8")
    (run_folder / "resume_source.txt").write_text(str(verified_path) + "\n", encoding="utf-8")
    print("Resuming correctness only. Output folder:", run_folder)
    return run_correctness_stage(verified_file, run_folder)



if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
