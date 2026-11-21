"""Run selected Python and Lean examples on the *same* inputs.

This is TESTING, not proof of universal Python/Lean equivalence.
Python execution is enabled only for user-approved/trusted source files.
Requires an existing Lean 4 + Mathlib Lake project and a working `lake` binary.
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

# Explicitly small, reproducible cases: no random sampling or LLM-generated tests.
DEFAULT_CASES: dict[str, list[list[Any]]] = {
    'sum_list': [[[]], [[1, 2, 3]], [[-3, 1, 6]], [[0, 0]]],
    'sum_positive': [[[]], [[1, 2, 3]], [[-3, 1, 6]], [[-2, -7]]],
    'reverse_acc': [[[], []], [[1, 2, 3], []], [[-2, 0, 9], [4]], [[1], [5, 6]]],
    'maximum_acc': [[[], 0], [[1, 3, -2], 0], [[-5, -2], -10]],
    'stack_push_pop': [[[], 4], [[1, 2], 7], [[0, -1], 0]],
    'factorial': [[0], [1], [2], [5]],
    'binary_search': [[[], 1], [[1, 3, 5, 9], 3], [[1, 3, 5, 9], 10]],
}

# This subprocess is a resource limit, NOT a security boundary. Only run trusted code.
PYTHON_WORKER = r'''
import json, sys
payload = json.loads(sys.stdin.read())
ns = {'__builtins__': {'len': len, 'range': range, 'abs': abs,
                       'min': min, 'max': max, 'sum': sum,
                       'int': int, 'list': list, 'bool': bool, 'str': str}}
try:
    exec(compile(payload['source'], '<trusted-program>', 'exec'), ns, ns)
    fn = ns[payload['function']]
    answers = []
    for args in payload['samples']:
        try:
            value = fn(*args)
            if type(value) not in (int, bool, list):
                raise TypeError('Unsupported return type for differential test')
            if type(value) is list and not all(type(x) is int for x in value):
                raise TypeError('Only List Int outputs are supported')
            answers.append({'ok': True, 'value': value})
        except Exception as e:
            answers.append({'ok': False, 'error': type(e).__name__ + ': ' + str(e)})
    print(json.dumps({'answers': answers}))
except Exception as e:
    print(json.dumps({'fatal': type(e).__name__ + ': ' + str(e)}))
'''


def _literal(value: Any) -> str:
    if type(value) is bool:
        return 'true' if value else 'false'
    if type(value) is int:
        return str(value) if value >= 0 else f'({value})'
    if type(value) is list and all(type(x) is int for x in value):
        return '[' + ', '.join(_literal(x) for x in value) + ']'
    raise TypeError(f'Differential-test value not in Int/Bool/List Int subset: {value!r}')


def run_differential(source: str, verified_definition: str, name: str,
                     examples: list[list[Any]], lean_project: Path, *,
                     trusted_python: bool = False, python_timeout: int = 5,
                     lean_timeout: int = 150) -> dict:
    """Return verifiable test outcomes, or throw on missing compiler/test setup.

    verified_definition can include `termination_by` and `decreasing_by`.
    Does not accept a theorem proof: test the translated function itself.
    """
    if not trusted_python:
        raise ValueError('Refusing to execute Python without trusted_python=True')
    if not lean_project.is_dir():
        raise FileNotFoundError(f'Lean project does not exist: {lean_project}')
    if not examples:
        raise ValueError('At least one example is required')
    payload = {'source': source, 'function': name, 'samples': examples}
    py = subprocess.run([sys.executable, '-I', '-c', PYTHON_WORKER],
                        input=json.dumps(payload), capture_output=True,
                        text=True, timeout=python_timeout, check=False)
    if py.returncode != 0:
        raise RuntimeError(f'Python execution failed: {py.stderr[-2000:]}')
    data = json.loads(py.stdout)
    if 'fatal' in data:
        raise RuntimeError('Python fixture failed: ' + data['fatal'])
    answers = data['answers']
    if len(answers) != len(examples):
        raise RuntimeError('Wrong number of Python test results')
    errors = [(i, r.get('error')) for i, r in enumerate(answers) if not r.get('ok')]
    if errors:
        return {
            'status': 'python_exception_not_modelled', 'passed': False,
            'unmodelled_exceptions': errors,
            'note': 'Current Lean total functions do not necessarily reproduce Python exceptions.',
        }

    code = ['import Mathlib', '', verified_definition.strip(), '']
    for i, (args, result) in enumerate(zip(examples, answers)):
        call = f'({name} ' + ' '.join(f'({_literal(x)})' for x in args) + ')'
        expected = _literal(result['value'])
        # Let Lean itself compare the value; only a marker and true/false
        # need parsing. Each input is evaluated independently in Lean.
        code.append(f'#eval IO.println ("DIFF_CASE_{i:03d}=" ++ '
                    f'toString (decide ({call} = {expected})))')
    lean_source = '\n'.join(code) + '\n'
    with tempfile.TemporaryDirectory(prefix='python_lean_diff_') as d:
        file = Path(d) / 'DifferentialCheck.lean'
        file.write_text(lean_source, encoding='utf-8')
        result = subprocess.run(['lake', 'env', 'lean', str(file)], cwd=lean_project,
                                capture_output=True, text=True,
                                timeout=lean_timeout, check=False)
    if result.returncode:
        return {'status': 'lean_check_failed', 'passed': False,
                'compiler_stdout': result.stdout[-4000:],
                'compiler_stderr': result.stderr[-4000:]}
    observed = {}
    for match in re.finditer(r'(?m)^DIFF_CASE_(\d{3})=(true|false)\s*$', result.stdout):
        observed[int(match.group(1))] = match.group(2) == 'true'
    if len(observed) != len(examples):
        return {'status': 'lean_output_incomplete', 'passed': False,
                'compiler_stdout': result.stdout[-4000:],
                'expected_markers': len(examples), 'found_markers': len(observed)}
    rows = [{'args': args, 'python_output': r['value'],
             'lean_agrees': observed[i]} for i, (args, r) in enumerate(zip(examples, answers))]
    return {'status': 'passed_examples' if all(observed.values()) else 'mismatch',
            'passed': all(observed.values()), 'count': len(rows), 'examples': rows,
            'note': 'Passing a finite sample does not prove semantic equivalence.'}


def main() -> int:
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('python_file', type=Path)
    parser.add_argument('--lean-project', type=Path, required=True)
    parser.add_argument('--verified-lean', type=Path,
                        help='If termination needed, give a file containing the compiled Lean def and termination block')
    parser.add_argument('--samples-json', type=Path, help='JSON list of positional argument lists')
    parser.add_argument('--trusted-python', action='store_true', required=True,
                        help='Required: only execute your own, reviewed Python functions')
    args = parser.parse_args()
    source = args.python_file.read_text(encoding='utf-8')
    import ast
    functions = [node for node in ast.parse(source).body if isinstance(node, ast.FunctionDef)]
    if len(functions) != 1:
        raise ValueError('Exactly one top-level Python function required for this CLI')
    name = functions[0].name
    if args.verified_lean:
        lean = args.verified_lean.read_text(encoding='utf-8').replace('import Mathlib', '', 1).strip()
        if '\ntheorem ' in lean:
            lean = lean.split('\ntheorem ', 1)[0].rstrip()
    else:
        from proto import translate
        lean = translate(source)
    cases = (json.loads(args.samples_json.read_text(encoding='utf-8'))
             if args.samples_json else DEFAULT_CASES.get(name))
    if cases is None:
        raise ValueError('No built-in cases; specify --samples-json')
    report = run_differential(source, lean, name, cases, args.lean_project,
                              trusted_python=args.trusted_python)
    print(json.dumps(report, indent=2))
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
