#!/usr/bin/env python3
"""Mixed CLP(Z) and CLP(Q) problems agree with enumeration.

Intent: CLP(Q) stage 5 (docs/2026-12-17-CLPQ.md) takes integer bounds from
CLP(Z) through domain_hook, and labeling runs the attribute hooks of every
value it tries. Random problems over small domains post clpq.lin and CLP(Z)
constraints in random order; the labeled solutions must be exactly the ones
brute-force enumeration finds, on the Core engine (query) and the reference
engine (trace). Unlabeled, a problem with an integer solution must succeed.
Domains are posted first; see problem().

    python3 test/clp_mixed.py "$(cabal list-bin exe:infera)" [--count N] [--seed S]
"""

import argparse
import itertools
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

VARS = ["X", "Y", "Z"]
QREL = {"=": lambda a, b: a == b, "!=": lambda a, b: a != b, "<": lambda a, b: a < b,
        "<=": lambda a, b: a <= b, ">": lambda a, b: a > b, ">=": lambda a, b: a >= b}
ZREL = {"#=": QREL["="], "#!=": QREL["!="], "#<": QREL["<"], "#<=": QREL["<="],
        "#>": QREL[">"], "#>=": QREL[">="]}

# Cases whose answers need no labeling: CLP(Z) bounds reach clpq.
FIXED = [
    ("X in 1..10, clpq.lin (Y = 2 * X), clpq.lin_max Y M", "M = 20"),
    ("clpq.lin (Y = 2 * X), X in 1..10, clpq.lin_min Y M", "M = 2"),
    ("clpq.lin (X + Y = 7), X in 0..10, Y in 0..10, X #>= 4, clpq.lin_max Y M", "M = 3"),
    ("X in 0..3, clpq.lin (X >= 5)", "false."),
    ("clpq.lin (X >= 5), X in 0..3", "false."),
    ("X in 0..10, clpq.lin (2 * X = 5)", "false."),
]


def linear(rng, vs):
    terms = []
    for v in vs:
        c = rng.choice([-3, -2, -1, 1, 1, 2, 3])
        terms.append((c, v))
    return terms, rng.randint(-6, 6)


def show(terms, const):
    text = " + ".join(f"{c} * {v}" if c != 1 else v for c, v in terms)
    return f"{text} + {const}" if const >= 0 else f"{text} - {-const}"


def value(terms, const, env):
    return sum(c * env[v] for c, v in terms) + const


def problem(rng):
    n = rng.choice([2, 2, 3])
    vs = VARS[:n]
    doms = {v: (rng.randint(-3, 1), rng.randint(2, 6)) for v in vs}
    # Domains come first: a value CLP(Q) forces on a variable without one may
    # be fractional, and CLP(Z) refuses fractions with a sort error, as it
    # refuses floats. The other constraints are posted in random order.
    posts = []
    for _ in range(rng.randint(1, 3)):
        sub = rng.sample(vs, rng.randint(1, n))
        posts.append(("q", linear(rng, sub), rng.choice(list(QREL)), rng.randint(-8, 8)))
    for _ in range(rng.randint(0, 2)):
        sub = rng.sample(vs, rng.randint(1, n))
        posts.append(("z", linear(rng, sub), rng.choice(list(ZREL)), rng.randint(-8, 8)))
    rng.shuffle(posts)
    posts = [("dom", v) for v in rng.sample(vs, n)] + posts
    goals, checks = [], []
    for p in posts:
        if p[0] == "dom":
            lo, hi = doms[p[1]]
            goals.append(f"{p[1]} in {lo}..{hi}")
        else:
            kind, (terms, const), rel, rhs = p
            if kind == "q":
                goals.append(f"clpq.lin ({show(terms, const)} {rel} {rhs})")
                checks.append((terms, const, QREL[rel], rhs))
            else:
                goals.append(f"{show(terms, const)} {rel} {rhs}")
                checks.append((terms, const, ZREL[rel], rhs))
    ranges = [range(doms[v][0], doms[v][1] + 1) for v in vs]
    sols = sorted(list(t) for t in itertools.product(*ranges)
                  if all(rel(value(terms, const, dict(zip(vs, t))), rhs) for terms, const, rel, rhs in checks))
    return vs, ", ".join(goals), sols


def ints(text):
    rows = re.findall(r"\[([^\[\]]*)\]", text.split("\n", 1)[0])
    return [[int(x) for x in re.findall(r"-?\d+", row)] for row in rows if row.strip()]


def run(cmd):
    return subprocess.run(cmd, capture_output=True, text=True, timeout=120)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binary")
    ap.add_argument("--count", type=int, default=60)
    ap.add_argument("--seed", type=int, default=3)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    probs = [problem(rng) for _ in range(a.count)]
    failures = []
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "mixed.infera"
        lines = ['<- import "std/clpq".']
        for i, (vs, goals, _) in enumerate(probs):
            tup = "[" + ", ".join(vs) + "]"
            lines += [f"p{i} : unsafe.", f"p{i} L <- findall {tup} ({goals}, label {tup}) L.",
                      f"u{i} : unsafe.", f"u{i} <- {goals}."]
        for i, (goal, _) in enumerate(FIXED):
            lines += [f"f{i} : unsafe.", f"f{i} M <- {goal}." if "M" in goal else f"f{i} <- {goal}."]
        path.write_text("\n".join(lines) + "\n")
        check = run([a.binary, "check", str(path)])
        if check.returncode:
            sys.exit("check failed:\n" + check.stdout + check.stderr)
        for engine, cmd in (("core", lambda q: [a.binary, "query", str(path)]),
                            ("reference", lambda q: [a.binary, "trace", str(path), q])):
            for i, (vs, goals, sols) in enumerate(probs):
                if engine == "core":
                    qpath = Path(d) / f"q{i}.infera"
                    qpath.write_text(path.read_text() + f"> p{i} L?\n> once u{i}?\n")
                    out = run([a.binary, "query", str(qpath)])
                    text = out.stdout
                    labeled, unlabeled = text.split(f"> once u{i}")
                else:
                    out = run(cmd(f"p{i} L?"))
                    labeled = out.stdout
                    unlabeled = run(cmd(f"once u{i}?")).stdout
                if out.returncode or "Error" in out.stdout + out.stderr:
                    failures.append(f"{engine} p{i}: {goals}\n  fault: {(out.stdout + out.stderr).strip()[-300:]}")
                    continue
                got = sorted(ints(labeled.split("L =", 1)[1])) if "L =" in labeled else None
                if got != sols:
                    failures.append(f"{engine} p{i}: {goals}\n  expected {sols}\n  got      {got}")
                if sols and "false." in unlabeled:
                    failures.append(f"{engine} u{i}: {goals}\n  failed with integer solutions {sols[:3]}")
            for i, (goal, want) in enumerate(FIXED):
                q = f"f{i} M?" if "M" in goal else f"f{i}?"
                if engine == "core":
                    qpath = Path(d) / f"f{i}.infera"
                    qpath.write_text(path.read_text() + f"> {q}\n")
                    text = run([a.binary, "query", str(qpath)]).stdout
                else:
                    text = run(cmd(q)).stdout
                if want not in text.splitlines()[-1:] and want not in text:
                    failures.append(f"{engine} f{i}: {goal}\n  expected {want}\n  got {text.strip()[-200:]}")
    total = len(probs) + len(FIXED)
    if failures:
        print("\n".join(failures))
        sys.exit(f"Mixed CLP: {len(failures)} failures over {total} problems x 2 engines")
    print(f"Mixed CLP: {len(probs)} random problems (seed {a.seed}) and {len(FIXED)} fixed cases agree "
          f"with enumeration on both engines")


if __name__ == "__main__":
    main()
