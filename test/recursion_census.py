#!/usr/bin/env python3
"""Keep shipped std modules and examples explicit about unproven recursion."""
import argparse
import json
import os
import re
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    args = parser.parse_args()
    binary = str(args.binary.resolve())
    files = sorted(ROOT.glob('std/*.infera')) + sorted(ROOT.glob('examples/*.infera'))
    count = 0
    for path in files:
        result = subprocess.run([binary, 'check', '--json', str(path)], env=dict(os.environ, GHCRTS='-N1'),
                                text=True, capture_output=True, cwd=ROOT, timeout=60)
        report = json.loads(result.stdout)
        failures = [d for d in report['diagnostics'] if d['code'] == 'partial-recursion']
        # Some declaration tutorials intentionally contain sort errors. This
        # census gates recursion acknowledgements, not those teaching fixtures.
        assert result.returncode in (0, 1), (path, result.stderr)
        errors = [d for d in report['diagnostics'] if d['severity'] == 'error']
        # std/delimited faults on purpose (no exceptions in Infera): its
        # fault_* helpers take an int and are called with an atom naming
        # the fault. Only those calls may be sort errors there.
        deliberate_faults = path.name == 'delimited.infera' and all(
            d['code'] == 'call-sort-mismatch' and re.search(r'\bfault_[a-z_]+/1\b', d['message'])
            for d in errors)
        assert not errors or deliberate_faults or (path.name == 'v2_decls.infera'
                              and all(d['code'] == 'call-sort-mismatch' for d in errors)), (path, errors)
        assert not failures, (path, failures)
        count += len(report['predicates'])
    print(f'Recursion census: {len(files)} files, {count} predicate verdicts, no unacknowledged partial recursion')


if __name__ == '__main__':
    main()
