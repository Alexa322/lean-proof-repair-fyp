#!/usr/bin/env python3
"""Freeze Stage 3.3 at the official 3.3.16 benchmark, archive later experiments.

Usage from parser Git root:
  python freeze_stage33.py --dry-run
  python freeze_stage33.py --apply

--apply performs local moves, offline tests, a git commit, and a normal push.
Nothing is force-pushed; archived experiments remain on disk outside the repo.
"""
from __future__ import annotations

import argparse
import ast
import datetime as dt
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

BASELINE = 16
LATER = r'(?:1[7-9]|2[0-9]|3[0-1])'  # Stage 3.3.17 ... 3.3.31
BENCHMARK_SEEDS = (
    'run_original_five_stage3_3_16.py',
    'verify_stage316_baseline.py',
    'test_stage3_3_16.py',
    'differential_test.py',
    'semantic_guard.py',
    'promptAgent.py',
    'proto.py',
)
OFFLINE_TESTS = [f'test_stage3_3_{n}' for n in range(8, 17)]
ARCHIVE_OLD_PREBASELINE_CONSOLE = re.compile(r'^stage3(?:1[2-5])_.*console\.txt$')
ARCHIVE_LATER_PREFIX = re.compile(r'^stage3' + LATER + r'_')
ARCHIVE_LATER_README = re.compile(r'^README_STAGE3' + LATER + r'_')
ARCHIVE_LATER_REPLAY = re.compile(r'^replay_stage3' + LATER + r'_')
ARCHIVE_LATER_TEST = re.compile(r'^test_stage3' + LATER + r'_')
ARCHIVE_LATER_PROBE = re.compile(r'^probe_stage3' + LATER + r'_')
ARCHIVE_LATER_CONTROLLER = re.compile(r'^stage33' + LATER + r'_controller\.py$')
VERSIONED_README = re.compile(r'^README_STAGE3_3_(\d+)\.md$')
VERSIONED_RUNNER = re.compile(r'^run_original_five_stage3_3_(\d+)\.py$')
VERSIONED_TEST = re.compile(r'^test_stage3_3_(\d+)(?:_\w+)?\.py$')
VERSIONED_REVIEW = re.compile(r'^STAGE3_3_(\d+)_.*\.md$')
RUN_EVALUATIONS = re.compile(r'^opus_only_five_stage3_3_(\d+)$')
EARLY_SPECIAL = {'README_BINARY_EQUATION_PROBE.md', 'README_BINARY_FDIV_PROBE.md', 'README_SCOPE_PROBE.md'}
BASELINE_ARTIFACTS = {
    'stage316_baseline_verification.json',
    'stage316_real_binary_trace_fixtures.json',
    'stage316_full_five_console.txt',
    'stage316_reverse_acc_console.txt',
    'stage316_stack_push_pop_console.txt',
    'FYP_STAGE316_METHODOLOGY_RESULTS.md',
    'README_BASELINE_PACKET.md',
    'README_STAGE3_3_16.md',
}
GITIGNORE_LINES = [
    '',
    '# Stage 3.3 freeze: secrets, virtualenvs, and generated files',
    '.env', '.env.*', '!.env.example', '.venv/', '.venv1/', '.idea/',
    '.DS_Store', '__pycache__/', '*.py[cod]',
    'runs/',
    'stage*_console.txt',
    'stage*_replay*/',
    '*.log',
]
STAGE_ROOT_SUFFIXES = {'.py', '.md', '.json', '.lean', '.toml', '.yaml', '.yml', '.cfg', '.ini', '.sh'}
BENCHMARK_ALLOWED = {'.py', '.md', '.json', '.lean', '.txt', '.toml', '.yaml', '.yml', '.csv'}


def run(cmd: list[str], cwd: Path, *, check=True, capture=False):
    return subprocess.run(cmd, cwd=str(cwd), check=check, text=True,
                          stdout=subprocess.PIPE if capture else None,
                          stderr=subprocess.PIPE if capture else None)


def git(root: Path, *args: str, check=True, capture=False):
    return run(['git', *args], root, check=check, capture=capture)


def should_archive(name: str) -> bool:
    if name in BASELINE_ARTIFACTS or name == 'stage331_localized_repair.py':
        return False
    for pattern in (VERSIONED_README, VERSIONED_RUNNER, VERSIONED_TEST, VERSIONED_REVIEW):
        match = pattern.fullmatch(name)
        if match:
            return BASELINE < int(match.group(1)) <= 31
    if ARCHIVE_LATER_CONTROLLER.fullmatch(name):
        return True
    if (ARCHIVE_LATER_PREFIX.match(name) or ARCHIVE_LATER_README.match(name)
            or ARCHIVE_LATER_REPLAY.match(name) or ARCHIVE_LATER_TEST.match(name)
            or ARCHIVE_LATER_PROBE.match(name)):
        return True
    return bool(ARCHIVE_OLD_PREBASELINE_CONSOLE.fullmatch(name)) or name in EARLY_SPECIAL


def local_dependencies(src: Path, modules: set[str]) -> set[str]:
    try:
        tree = ast.parse(src.read_text(encoding='utf-8'))
    except (UnicodeError, SyntaxError, OSError):
        # Fail safe: the caller will leave any candidate referenced literally.
        return set()
    output: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                base = alias.name.split('.')[0]
                if base in modules:
                    output.add(base)
        elif isinstance(node, ast.ImportFrom) and node.module:
            base = node.module.split('.')[0]
            if base in modules:
                output.add(base)
        # Check direct dynamic imports of literal module names too.
        elif (isinstance(node, ast.Call) and node.args and
              isinstance(node.args[0], ast.Constant) and
              isinstance(node.args[0].value, str)):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == '__import__':
                base = node.args[0].value.split('.')[0]
                if base in modules:
                    output.add(base)
            elif (isinstance(fn, ast.Attribute) and fn.attr == 'import_module'):
                base = node.args[0].value.split('.')[0]
                if base in modules:
                    output.add(base)
    return output


def protected_dependencies(root: Path, candidates: set[Path]) -> set[Path]:
    files = {p.stem: p for p in root.glob('*.py') if p.is_file()}
    remaining = set(files.values()) - candidates
    # Every retained Python file is a seed, not just the baseline runner:
    # no surviving code should lose a static imported module.
    stack = list(remaining)
    seen = set()
    protected = set()
    while stack:
        item = stack.pop()
        if item in seen:
            continue
        seen.add(item)
        for name in local_dependencies(item, set(files)):
            target = files[name]
            if target in candidates:
                protected.add(target)
            stack.append(target)
    return protected


def chosen_paths(root: Path) -> tuple[list[Path], list[Path]]:
    candidates = {p for p in root.iterdir() if should_archive(p.name) and p.name not in {'.git', '.env'}}
    protected = protected_dependencies(root, candidates)
    candidates -= protected
    evalroot = root / 'runs' / 'evaluations'
    if evalroot.is_dir():
        for p in evalroot.iterdir():
            match = RUN_EVALUATIONS.fullmatch(p.name)
            if match and BASELINE < int(match.group(1)) <= 31:
                candidates.add(p)
    # Do not touch ANY earlier or current baseline evaluation directories.
    return sorted(candidates), sorted(protected)


def tracked_dirty(root: Path) -> bool:
    return (git(root, 'diff', '--quiet', check=False).returncode != 0 or
            git(root, 'diff', '--cached', '--quiet', check=False).returncode != 0)


def ignored(root: Path, rel: str) -> bool:
    return git(root, 'check-ignore', '-q', '--', rel, check=False).returncode == 0


def make_freeze_note(archive_dir: Path, archive_count: int) -> str:
    return f'''# Stage 3.3 — frozen evaluation baseline

**Frozen on:** {dt.date.today().isoformat()}
**Official comparable five-case evaluation:** Stage 3.3.16.
**Verified correctness:** 3/5 (`reverse_acc`, `maximum_acc`, `stack_push_pop`).
**Not verified for correctness:** `factorial`, `binary_search`.

The 3.3.17–3.3.31 runs are exploratory diagnostic evaluations, **not a replacement full-five benchmark**. The latest focused factorial run did not improve the official result.

The active implementation is `run_original_five_stage3_3_16.py` together with its imported dependencies. Validation evidence includes `stage316_baseline_verification.json`, `FYP_STAGE316_METHODOLOGY_RESULTS.md`, `stage316_full_five_console.txt`, and the original Stage 3.3.16 run left under `runs/` (gitignored). The benchmark inputs remain in `benchmark_five_cases/`.

**Offline regression command:**

```bash
python -m unittest -q {' '.join(OFFLINE_TESTS)}
```

**Archived diagnostic experiments:** {archive_count} top-level files/directories are moved to a *local, external* backup:

```
../{archive_dir.name}
```

This backup is **not pushed to GitHub**. Preserve it separately if you need an audit trail for later-stage discussion. No proof has been added or modified in this freeze.

**Next step:** Stage 3.4 — FYP evaluation and documentation, not further Stage 3.3.x diagnostic iterations.
'''


def to_stage(root: Path) -> list[str]:
    paths: list[str] = []
    for p in root.iterdir():
        if not p.is_file() or p.name in {'.env', '.DS_Store'}:
            continue
        if (p.suffix in STAGE_ROOT_SUFFIXES or p.name in {'Makefile', 'Dockerfile'}
                or p.name.startswith('requirements') and p.suffix == '.txt'):
            paths.append(p.name)
    bench = root / 'benchmark_five_cases'
    if bench.is_dir():
        for p in bench.rglob('*'):
            if not p.is_file():
                continue
            if any(part.startswith('.') or part in {'__pycache__', '.venv', '.venv1'}
                   for part in p.relative_to(bench).parts):
                continue
            if p.suffix in BENCHMARK_ALLOWED:
                paths.append(str(p.relative_to(root)))
    paths.append('.gitignore')
    # The preserved baseline console is deliberately exempted from the generic
    # stage*_console.txt .gitignore rule in a later git-add -f.
    return sorted(set(paths))


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument('--dry-run', action='store_true')
    mode.add_argument('--apply', action='store_true')
    args = ap.parse_args()
    root = Path.cwd().resolve()
    if not (root / '.git').is_dir():
        print('STOP: run from the parser Git repository root containing .git/', file=sys.stderr)
        return 2
    if not all((root / x).is_file() for x in BENCHMARK_SEEDS[:3]):
        print('STOP: Stage 3.3.16 runner, verifier, or tests missing; nothing changed.', file=sys.stderr)
        return 2
    branch = git(root, 'branch', '--show-current', capture=True).stdout.strip()
    if not branch:
        print('STOP: detached HEAD; use a regular working branch.', file=sys.stderr)
        return 2
    remote = git(root, 'remote', 'get-url', 'origin', check=False, capture=True)
    if remote.returncode:
        print('STOP: no origin remote; configure your GitHub remote before applying.', file=sys.stderr)
        return 2
    if 'github.com' not in remote.stdout.lower():
        print('STOP: origin does not appear to be GitHub; inspect git remote -v.', file=sys.stderr)
        return 2
    tracked = git(root, 'ls-files', '-z', capture=True).stdout.split('\0')
    secret_names = [p for p in tracked if p and any(
        part == '.env' or (part.startswith('.env.') and part != '.env.example')
        or part in {'.venv', '.venv1', '__pycache__'}
        or part.endswith(('.pem', '.p12', '.pfx', '.key'))
        for part in Path(p).parts)]
    if secret_names:
        print(f'STOP: Git already tracks private files: {secret_names}. Untrack them and rotate exposed secrets as necessary.', file=sys.stderr)
        return 2
    if tracked_dirty(root):
        print('STOP: existing tracked or staged changes. Review `git status` and commit/stash first.', file=sys.stderr)
        return 2

    candidates, protected = chosen_paths(root)
    now = dt.datetime.now().strftime('%Y%m%d_%H%M%S')
    archive_dir = root.parent / f'{root.name}_stage33_archive_{now}'
    print(f'Git branch: {branch}')
    print(f'GitHub origin: {remote.stdout.strip()}')
    print(f'Archived outside Git: {archive_dir}')
    print(f'Candidates to MOVE to backup (not permanently erase): {len(candidates)}')
    print('Sample:', *[str(p.relative_to(root)) for p in candidates[:25]], sep='\n  ')
    if len(candidates) > 25:
        print(f'  ... and {len(candidates)-25} more')
    if protected:
        print('Excluded from cleanup because surviving Python files import them:')
        for p in protected:
            print('  ', p.name)
    print('Stage 3.3.16 benchmark, earlier stages, and all other runs/ remain intact.')
    if args.dry_run:
        print('\nDRY RUN ONLY. To execute: python freeze_stage33.py --apply')
        return 0

    # Abort before touching files if the backup destination somehow exists.
    if archive_dir.exists():
        print('STOP: archive destination already exists.', file=sys.stderr)
        return 2
    archive_dir.mkdir(parents=True)
    moved: list[tuple[Path, Path]] = []
    original_ignore = (root / '.gitignore').read_bytes() if (root / '.gitignore').exists() else None
    freeze_note = root / 'STAGE3_3_FREEZE.md'
    if freeze_note.exists():
        print('STOP: STAGE3_3_FREEZE.md already exists; no files moved.', file=sys.stderr)
        archive_dir.rmdir()
        return 2
    try:
        for src in candidates:
            target = archive_dir / src.relative_to(root)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.move(str(src), str(target))
            moved.append((src, target))
        with (archive_dir / 'MOVED_FILES.txt').open('w', encoding='utf-8') as fh:
            fh.write('\n'.join(str(src.relative_to(root)) for src, _ in moved) + '\n')
        gi = root / '.gitignore'
        old = gi.read_text(encoding='utf-8') if gi.exists() else ''
        # This only adds absent exact rules, preserving the user's existing file.
        extra = [line for line in GITIGNORE_LINES if line and line not in old.splitlines()]
        if extra:
            gi.write_text(old.rstrip('\n') + '\n' + '\n'.join(extra) + '\n', encoding='utf-8')
        freeze_note.write_text(make_freeze_note(archive_dir, len(moved)), encoding='utf-8')

        # Static import safety check after the move: all modules imported by
        # retained local files must still exist.
        missing = []
        archived_modules = {p.stem for src, _ in moved if src.suffix == '.py' for p in [src]}
        for source in root.glob('*.py'):
            referenced = local_dependencies(source, archived_modules)
            if referenced:
                missing.append((source.name, sorted(referenced)))
        if missing:
            raise RuntimeError(f'Archived imports still referenced: {missing}')
        print('\nRunning offline Stage 3.3.8–3.3.16 unit tests (no Opus calls)...')
        run([sys.executable, '-m', 'unittest', '-q', *OFFLINE_TESTS], root)
    except Exception as exc:
        # Moves happen before any commit. Restore on any validation failure.
        for src, target in reversed(moved):
            src.parent.mkdir(parents=True, exist_ok=True)
            if target.exists() and not src.exists():
                shutil.move(str(target), str(src))
        if original_ignore is not None:
            (root / '.gitignore').write_bytes(original_ignore)
        elif (root / '.gitignore').exists():
            (root / '.gitignore').unlink()
        if freeze_note.exists():
            freeze_note.unlink()
        print(f'ABORT: offline validation failed; files restored. Details: {exc}', file=sys.stderr)
        return 3

    # Staging: do not use `git add -A .` (it can accidentally pick up secrets).
    # Track the archival deletions, and explicitly stage only surviving source/docs.
    git(root, 'add', '-u', '--', '.')
    paths = to_stage(root)
    for item in paths:
        if ignored(root, item) and item != '.gitignore':
            continue
        git(root, 'add', '--', item)
    for item in sorted(BASELINE_ARTIFACTS):
        if item.endswith('_console.txt') and (root / item).is_file():
            git(root, 'add', '-f', '--', item)

    forbidden = re.compile(r'(?:^|/)(?:\.env(?:\..+)?|\.venv1?|\.idea|__pycache__|\.DS_Store)(?:/|$)|(?:^|/).*\.(?:pem|p12|pfx|key)$')
    staged_added = git(root, 'diff', '--cached', '--name-only', '--diff-filter=ACMR', capture=True).stdout.splitlines()
    bad = [x for x in staged_added if forbidden.search(x) or x.startswith('runs/')]
    if bad:
        print('STOP: forbidden staged paths. Nothing committed or pushed:', bad, file=sys.stderr)
        print('Review `git diff --cached --name-status`, then `git reset` if needed.', file=sys.stderr)
        return 4
    git(root, 'diff', '--cached', '--check')
    print('\nSTAGED SUMMARY:')
    git(root, 'diff', '--cached', '--stat')
    if git(root, 'diff', '--cached', '--quiet', check=False).returncode == 0:
        print('No changes to commit. Archive remains at:', archive_dir)
        return 0
    git(root, 'commit', '-m', 'Freeze Stage 3.3 at verified five-case baseline')
    print('\nPushing normally to GitHub (no --force)...')
    pushed = git(root, 'push', '-u', 'origin', 'HEAD', check=False)
    if pushed.returncode:
        print('COMMIT CREATED LOCALLY, but push failed (e.g., authentication or branch protection).', file=sys.stderr)
        print('Retry after resolving the issue: git push -u origin HEAD', file=sys.stderr)
        return 5
    print('\nSUCCESS: cleanup committed and pushed. Backup:', archive_dir)
    git(root, 'status', '--short')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
