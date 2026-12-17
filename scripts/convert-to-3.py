#!/usr/bin/env python3
"""Convert Infera 2.x programs to 3.0 where the change is mechanical.

    python3 scripts/convert-to-3.py [--infera BIN] [--dry-run] PATH...

PATH is a file or a folder (searched for .infera and .nprolog files). The
converter rewrites the files in place and prints what it changed and what it
left for a person. It does:

- rename foo.nprolog to foo.infera;
- turn imports by module ID ("mod#hash", looked up in neoprolog.conf or
  infera.conf) into paths relative to the importing file ("./lib/mod"), and
  qualified names mod:f into mod.f;
- add an alias for each name a file uses from an imported standard module
  other than the prelude (split <- alias str.split.);
- replace the names 3.0 removed: false, all_distinct, labeling, memberchk, dif
  (false only where check reports it as a goal, not in data);
- split `unsafe` into `partial` (recursion not proved total) and `unsafe`
  (cut, dynamic facts or output), as `infera check --json` reports them.

It reports, without changing, what needs a person: anything it could not
resolve, lines it is unsure of, and IO that 3.0 moved into io predicates
(output and file reads in pure code, effects in queries), each with the line
and the replacement check names.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PRELUDE = {'list', 'order', 'aggregate'}

# The standard library's public names by module, read from std/ beside this
# script.
def std_names():
    names = {}
    for path in sorted((ROOT / 'std').glob('*.infera')):
        heads = set()
        for line in path.read_text().splitlines():
            m = re.match(r'([a-z][A-Za-z0-9_]*)\b(?![.:]|\s*:)', line)
            if m and not line.startswith('<-') and not m.group(1).startswith('std_'):
                heads.add(m.group(1))
        names[path.stem] = heads
    return names


def find_conf(start):
    """The module map 2.x used: the nearest neoprolog.conf or infera.conf."""
    for folder in [start, *start.parents, Path.cwd(), Path.home() / 'nprolog']:
        for name in ('neoprolog.conf', 'infera.conf'):
            conf = folder / name
            if conf.is_file():
                entries = {}
                for line in conf.read_text().splitlines():
                    parts = line.split(None, 1)
                    if len(parts) == 2 and not line.startswith('#'):
                        target = Path(parts[1].strip())
                        entries[parts[0]] = target if target.is_absolute() else conf.parent / target
                return entries
    return {}


def relative_ref(from_file, target):
    rel = os.path.relpath(target.with_suffix(''), from_file.parent)
    return rel if rel.startswith('..') else './' + rel


REMOVED = [
    # labeling [min C] Vs -> minimize C (label Vs)
    (re.compile(r'\blabeling \[min (\((?:[^()]|\([^()]*\))*\)|[^\]\s]+)\] (\[[^\]]*\]|[A-Z_][A-Za-z0-9_]*)'),
     r'minimize \1 (label \2)'),
    (re.compile(r'\blabeling (?=[\[A-Z_])'), 'label '),
    (re.compile(r'\ball_distinct\b'), 'all_different'),
    # memberchk X L -> once (member X L), for simple arguments
    (re.compile(r'\bmemberchk ((?:\([^()]*\)|[^\s(),]+)) ((?:\[[^\]]*\]|\([^()]*\)|[^\s(),.]+))'),
     r'once (member \1 \2)'),
    # dif A B -> A != B, for simple arguments
    (re.compile(r'\bdif ((?:\([^()]*\)|[^\s(),]+)) ((?:\([^()]*\)|[^\s(),.]+))'), r'\1 != \2'),
]


def false_goals(text, start, end):
    """Replace false with fail between two offsets, outside lists, strings and
    comments: there it is a goal, in a list it is data."""
    out, depth, quote, i = [], 0, None, start
    while i < end:
        c = text[i]
        if quote:
            if c == quote and text[i - 1] != '\\':
                quote = None
        elif c in '"\'':
            quote = c
        elif c == '#':
            j = text.find('\n', i, end)
            j = end if j < 0 else j
            out.append(text[i:j])
            i = j
            continue
        elif c == '[':
            depth += 1
        elif c == ']':
            depth -= 1
        elif depth == 0 and text.startswith('false', i) and not (text[i - 1:i].isalnum() or text[i - 1:i] in '_.') \
                and not (text[i + 5:i + 6].isalnum() or text[i + 5:i + 6] == '_'):
            out.append('fail')
            i += 5
            continue
        out.append(c)
        i += 1
    return text[:start] + ''.join(out) + text[end:]


def strip_comment(line):
    out, quote = [], None
    for i, c in enumerate(line):
        if quote:
            out.append(c)
            if c == quote and line[i - 1] != '\\':
                quote = None
        elif c in '"':
            quote = c
            out.append(c)
        elif c == '#':
            break
        else:
            out.append(c)
    return ''.join(out)


def convert_text(path, text, std, notes):
    # Imports by module ID, and mod:f.
    conf = None
    def import_ref(m):
        nonlocal conf
        ref, rest = m.group(1), m.group(2)
        if '#' not in ref:
            return m.group(0)
        if conf is None:
            conf = find_conf(path.parent)
        target = conf.get(ref)
        if target is None:
            notes.append(f'{path}: import "{ref}" is not in a neoprolog.conf or infera.conf; write it as <- import "./PATH".')
            return m.group(0)
        name = ref.split('#', 1)[0]
        new = relative_ref(path, target)
        alias = '' if Path(new).name == name or rest.strip() else f' as {name}'
        return f'<- import "{new}"{alias}{rest}'
    text = re.sub(r'<-\s*import\s+"([^"]+)"((?:\s+as\s+[a-z][A-Za-z0-9_]*)?\s*\.)', import_ref, text)
    text = re.sub(r'\b([a-z][A-Za-z0-9_]*):([a-z][A-Za-z0-9_]*)\b', r'\1.\2', text)
    # Removed names.
    for pattern, replacement in REMOVED:
        text = pattern.sub(replacement, text)
    if re.search(r'\b(memberchk|dif|labeling)\b', '\n'.join(strip_comment(l) for l in text.splitlines())):
        notes.append(f'{path}: a removed name (memberchk, dif or labeling) has arguments the converter could not rewrite.')
    # Aliases for names used from imported standard modules.
    imported = re.findall(r'<-\s*import\s+"std/([a-z]+)"\s*\.', text)
    own = set(re.findall(r'^([a-z][A-Za-z0-9_]*)\b', text, flags=re.M))
    code = '\n'.join(strip_comment(l) for l in text.splitlines())
    aliases = []
    for module in imported:
        if module in PRELUDE:
            continue
        for name in sorted(std.get(module, ())):
            if name in own or f'{name} <- alias' in text:
                continue
            if re.search(r'(?<![\w.])' + re.escape(name) + r'\b(?!\.[a-z])', code):
                aliases.append(f'{name} <- alias {module}.{name}.')
    if aliases:
        lines = text.splitlines(keepends=True)
        last = max(i for i, l in enumerate(lines) if re.match(r'\s*<-\s*import\s', l))
        text = ''.join(lines[:last + 1]) + '\n'.join(aliases) + '\n' + ''.join(lines[last + 1:])
    return text


def check(path, infera):
    result = subprocess.run([infera, 'check', '--json', str(path)], capture_output=True, text=True)
    try:
        return json.loads(result.stdout), ''
    except ValueError:
        return None, result.stderr.strip() or result.stdout.strip()


def fix_false(path, infera, notes):
    """false as a goal: check reports the clause, false_goals rewrites it."""
    report, err = check(path, infera)
    if report is None:
        notes.append(f'{path}: infera check failed:\n{err}')
        return False
    text = path.read_text()
    offsets = [0]
    for line in text.splitlines(keepends=True):
        offsets.append(offsets[-1] + len(line))
    spans = sorted({(d['range']['start']['line'], d['range']['start']['character'],
                     d['range']['end']['line'], d['range']['end']['character'])
                    for d in report.get('diagnostics', [])
                    if d.get('code') == 'removed-name' and d['message'].startswith('false/0')
                    and Path(d['file']).resolve() == path.resolve()}, reverse=True)
    new = text
    for l0, c0, l1, c1 in spans:
        new = false_goals(new, offsets[l0] + c0, offsets[l1] + c1)
    if new != text:
        path.write_text(new)
        return True
    return False


def split_unsafe(path, infera, notes):
    """Rewrite `unsafe` by the reason check reports for each predicate."""
    report, err = check(path, infera)
    if report is None:
        notes.append(f'{path}: infera check failed, so unsafe was left as it is:\n{err}')
        return False
    facts = report.get('predicates', [])
    reasons = {}
    for fact in facts:
        if Path(fact['file']).resolve() == path.resolve():
            reasons.setdefault(fact['name'], set()).update(
                r for r in ('effects', 'recursion not proven total') if r in fact.get('unsafeReason', ''))
    lines = path.read_text().splitlines(keepends=True)
    changed = False
    for i, line in enumerate(lines):
        m = re.match(r'(\s*([a-z][A-Za-z0-9_.]*)\s*:\s*)(.*\bunsafe\b.*)$', line.rstrip('\n'))
        if not m or m.group(2) not in reasons:
            continue
        why = reasons[m.group(2)]
        words = []
        if 'effects' in why:
            words.append('unsafe')
        if 'recursion not proven total' in why and not re.search(r'\bpartial\b', m.group(3)):
            words.append('partial')
        if not words:
            continue  # check reports neither: leave it, check says it is unnecessary
        new = m.group(1) + re.sub(r'\bunsafe\b', ' '.join(words), m.group(3), count=1) + '\n'
        if new != line:
            lines[i] = new
            changed = True
    if changed:
        path.write_text(''.join(lines))
    return changed


def report_io(path, infera, notes):
    """IO moved to io predicates: list each place check reports, with its fix."""
    report, _ = check(path, infera)
    if report is None:
        return
    for d in report.get('diagnostics', []):
        if Path(d['file']).resolve() != path.resolve():
            continue
        moved = d.get('code') == 'effect-in-query' or (
            d.get('code') == 'removed-name' and not d['message'].startswith('false/0'))
        if moved:
            notes.append(f"{path}:{d['range']['start']['line'] + 1}: {d['message']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('paths', nargs='+', type=Path)
    parser.add_argument('--infera', default=shutil.which('infera') or 'infera')
    parser.add_argument('--dry-run', action='store_true', help='report only; change nothing')
    args = parser.parse_args()
    files = []
    for p in args.paths:
        files += sorted(p.rglob('*.nprolog')) + sorted(p.rglob('*.infera')) if p.is_dir() else [p]
    std = std_names()
    notes, changed = [], []
    for path in files:
        if path.suffix == '.nprolog':
            new = path.with_suffix('.infera')
            if new.exists():
                notes.append(f'{path}: {new.name} exists too; rename one by hand.')
                continue
            if not args.dry_run:
                path.rename(new)
            changed.append(f'{path} -> {new.name}')
            path = new
        text = path.read_text() if path.exists() else ''
        out = convert_text(path, text, std, notes)
        if out != text:
            changed.append(str(path))
            if not args.dry_run:
                path.write_text(out)
    if not args.dry_run:
        for path in files:
            path = path.with_suffix('.infera')
            if path.exists() and fix_false(path, args.infera, notes):
                changed.append(f'{path} (false as a goal is now fail)')
            if path.exists() and split_unsafe(path, args.infera, notes):
                changed.append(f'{path} (unsafe split into partial and unsafe)')
            if path.exists():
                report_io(path, args.infera, notes)
    for line in dict.fromkeys(changed):
        print('changed:', line)
    for note in notes:
        print('check by hand:', note)
    return 0


if __name__ == '__main__':
    sys.exit(main())
