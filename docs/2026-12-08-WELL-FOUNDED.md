# Well-founded negation

2026-12-08. Implemented. Negation through tabled recursion now has the
well-founded semantics: a goal is true, false or undefined.

## The defect

Tabling iterated a call's clauses to a fixpoint and only ever added
answers. With negation inside the recursion that is not a model of
anything:

```prolog
r <- not r.                                   # answered: true
move a b.  move b a.  move b c.  move c d.
win X <- move X Y, not (win Y).               # answered: a, b and c
```

`win a` holds only if `win b` does not, and both were reported. Stratified
negation (negating a predicate that is complete before it is read) was and
is correct. `infera check` reported nothing.

## Semantics

The well-founded model (Van Gelder, Ross and Schlipf) gives every ground
goal one of three values. A goal is **true** if it has a derivation whose
negated goals are false, **false** if every attempt to derive it fails or
runs through a loop with no way out, and **undefined** otherwise.

```
> r?
undefined.
> win X?
X = c
X = a (undefined)
X = b (undefined)
```

How the third value moves through a program:

| construct | result |
| --- | --- |
| a call | its true answers, then its undefined answers, each marked |
| `A, B` | undefined if either answer used is undefined |
| `not G` | fails if G has a true answer; undefined if G has only undefined answers; otherwise true |
| `forall C A` | `not (C, not A)` |
| `findall`, `bagof`, `setof`, `aggregate_all` | collects true and undefined answers; the collection is undefined if any answer in it is |
| `once G`, `(C -> A ; B)` | take the first answer of G or C with its value |

A query answer is printed with ` (undefined)` after its bindings, or as
`undefined.` when it has none. The value is not otherwise observable: there
is no predicate that tests it.

`(C -> A ; B)` with an undefined condition takes the first branch and marks
the answers; it does not also explore `B`. Collections and conditions over
a table that is still being computed are, as before, read at the fixpoint's
current state: they are not part of the well-founded model, which is
defined for negation only.

## Evaluation

The model is computed by the alternating fixpoint (Van Gelder 1989) over a
table of subgoals, in `subgoalModel` (`src/Infera/Engine/Reference.hs`).

Every tabled call reached from the first one is a subgoal, keyed by its
variant. Evaluation proceeds in rounds, and inside a round every
evaluation is two-valued, in one of two modes:

* a **possible** round overestimates the answers. A subgoal read through a
  negation is read from the certain estimates of earlier rounds.
* a **certain** round underestimates them. A subgoal read through a
  negation is read from the possible estimates.

Negation switches mode, so a subgoal below two negations is read from the
estimates of the round's own mode. A subgoal read outside any negation is
read from the answers of the current round, and a round ends at their least
fixpoint. A possible subgoal with no estimate yet may be true: the
enclosing negation fails. Certain estimates only grow and possible ones
only shrink, so the rounds converge. The certain answers are the true
ones; the possible answers that are not certain are undefined. Both are
stored as finished tables, the undefined answers under a second key
(`$undefined Key`), and every subgoal of the table is finished together.

A program that never reads a subgoal through a negation is finished by its
first round, with no undefined answers.

Each subgoal is evaluated again only when answers it read have changed. A
certain round continues from the previous one. A possible round keeps the
subgoals that do not depend on a changed estimate and recomputes the rest
from nothing, because possible answers may have to be withdrawn.

Outside a table (the query, untabled predicates) evaluation is ordinary and
finished tables are read three-valued: an undefined answer marks the
derivation (`ssUndefined`), and negation looks past undefined solutions for
a true one.

### Which engine

Only the reference engine evaluates the model. `Infera.Stratification`
decides before a query runs: a program needs it when some cycle of its call
graph passes through a negation and contains a tabled predicate. Such
programs run on the reference engine, as programs with attributed variables
already do. Everything else, including all stratified negation and
untabled recursion through negation (plain SLDNF, as in Prolog), runs on
the same engines as before.

The check is conservative: a goal that is a variable when the program is
analysed may call any predicate whose name appears as data, and any call
below a negation counts as negative. No shipped example other than
`win_game.nprolog` is routed.

When a program is not routed (a cycle built at run time that the analysis
could not see, or a caller using the reference engine directly), the
ordinary fixpoint notices a table read through a negation from a different
negation depth and the cycle's leader starts over with the subgoal table.

## Cost

The reference engine is the slowest one, so a routed program pays for the
whole query, not only for the cycle. Measured here (M-series Mac, debug-free
build, whole process including start-up of about 0.15 s):

| program | subgoals | time |
| --- | --- | --- |
| `win` on a random graph, 24 positions, out-degree 2 | 24 | 0.2 s |
| `win` on a chain of 64 positions | 64 | 0.4 s |
| `win` on a chain of 200 positions | 200 | 1.3 s |

A chain is the worst case for the alternation: each pair of rounds decides
one more position, so the number of rounds grows with its length.

## Tests

* `test/WellFoundedTest.hs`: the classic undefined programs, the game,
  routing, the unrouted path, and a property that compares every atom of
  random propositional programs with an independent alternating fixpoint.
* `test/cli.py` runs `examples/win_game.nprolog` and checks its answers.
* While developing, 2,700 random programs (propositional, with untabled
  helpers, double negation and `forall`, and first-order rules over small
  graphs) were compared with a grounding oracle; all agree.

## CLI reporting

`infera check` (text, `--json` and `--json --stdin`) reports the routing
decision as information, which leaves the exit status unchanged:

* `well-founded-semantics`, once per predicate of a negative cycle that
  contains a tabled predicate, at its first clause. The message names the
  predicates of the cycle and says its goals can be true, false or
  undefined.
* `well-founded-reference-engine`, once per program, at the first such
  predicate in source order: the program runs on the reference engine.

The notes use the same analysis as the routing (`negativeCycles` on the
inferred program), so stratified negation and untabled recursion through
negation get none. Of the shipped examples only `win_game.nprolog` and
`three_valued.nprolog` are noted.

`infera run` does not count an undefined `main` as a success. When `main`
finishes and a committed pure answer, if-then-else condition or parse on
the way rested on an undefined goal, it exits 1, like a failed `main`, and
writes `undefined: main is undefined in the well-founded model` to stderr.
A failed `main` stays silent with exit 1, a fault keeps exit 2, and an
explicit `halt` keeps its own status. An undefined goal on a branch that
later fails does not mark `main`, because that branch is not the one that
finished.

## Not done

* The other engines do not evaluate the model; routing is static.
* No answer-set (stable model) search: an undefined goal stays undefined.
