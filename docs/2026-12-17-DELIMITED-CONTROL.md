# Delimited continuations

Status: proposal, 17 December 2026, planned for [3.0](2026-12-17-V3-PLAN.md). Describes what `reset` and `shift` would
mean in Infera. Recommends a small library now and an engine version only if a
real program needs it.

## What they are

`reset G Ball K` runs `G`. If `G` calls `shift B`, the run stops, `Ball` is
unified with `B`, and `K` is the rest of `G` as a value. `resume K` continues
it. If `G` finishes without shifting, `K = none`.

```prolog
# A generator, and a handler that collects what it yields.
gen [].
gen [X | Xs] <- shift (yield X), gen Xs.

collect G Ys <- reset G Ball K, more K Ball Ys.
more none _ [].
more K (yield Y) [Y | Ys] <- K != none, collect (resume K) Ys.

> collect (gen [a, b, c]) Ys?        # Ys = [a, b, c]
```

The producer does not know what its handler does with each value: collect it,
sum it, stop early, or run two producers in step.

## What Infera has already

Elsewhere these are used to build tabling, coroutines and effects as
libraries. Infera has all three built in. What remains:

| use | today | with `shift` |
| --- | --- | --- |
| generators, two producers in step | pass state by hand, or `freeze` | direct style |
| user-defined effects (logging, state, choice) | thread a pair through a grammar | a handler |
| probabilistic programs | a meta-interpreter, as in `probabilistic.nprolog` | a handler over ordinary clauses |

These are conveniences; each has a workable form today.

## A library can do it for pure code

The goals that remain are a list in a meta-interpreter, so the continuation is
already a term. The [prototype][proto] does this in about 20 lines over
`clause/2` and runs the generator above. Its limits:

- it must be told which predicates to interpret, and `shift` works only inside
  them;
- cut inside interpreted clauses is not handled;
- it is slow: 1,000, 2,000 and 4,000 yields take 0.3, 1.0 and 4.4 s. The growth
  is quadratic, probably because `clause` copies the goal's arguments each time.

## Rules for either version

1. **Pure code only.** A continuation can be resumed twice or never. An effect
   grammar's world must be used exactly once, so `reset` and `shift` around an
   effect are refused, in the same place as effects under `findall`.
2. **A continuation may be resumed many times.** It is a value: each `resume`
   gets a fresh copy of the variables local to it, as `copy_term` would, while
   variables shared with the outside stay shared. (Decided 17 December
   2026.) SWI-Prolog shares instead, so a second `resume` sees the first
   one's bindings. That is cheaper but makes a continuation work only once.
3. **`shift` stops at a search boundary.** Inside `findall`, `not`, `forall`,
   `minimize`, an if-then-else condition or a tabled call, with the `reset`
   outside, there is no single "rest" to capture. It is a fault, as is `shift`
   with no `reset`.
4. **Cut is local.** A cut in a resumed continuation cannot remove choice points
   made before the `resume`.
5. **Constrained variables** captured in a continuation keep their constraints
   if shared. Copying local ones is refused at first, since `copy_term` does not
   copy CLP domains either.

## What the engine version needs

The Core keeps continuations as Haskell values (`Cont` in `Core/Run.hs`), so
finding the rest up to a `reset` marker is a walk, not a stack copy. The
difficulties are around it:

- Frames are reused when nothing else needs them. A captured frame must be
  excluded from reuse, and relocated by the collector.
- `Cont` records choice-stack positions for cuts and returns. They mean nothing
  after the capture, so `resume` has to rebase them.
- A continuation needs a term representation that can be copied, compared and
  printed. Other values in the language have all three.
- Native code has to leave through its bailout at `shift`.
- The reference engine composes searches as Haskell functions and has no
  continuation to capture. It would need an explicit goal stack first, or it
  can no longer check the Core's answers.

The last point makes this the largest of the current proposals.

## Analysis

A predicate that may `shift` does not simply succeed or fail, so determinism
and totality do not describe it. Calls to one are reported as not proven total,
like `call` with an unknown goal, until there is a declaration for it.

## Recommendation

1. **Now:** `std/delimited` from the prototype, with rules 1 to 4, cut handled,
   and the copying removed. *Accept when* generator, state and two-producer
   examples match hand-written versions, each rule has a test, and the time per
   yield is constant.
2. **Rewrite `probabilistic.nprolog`** as a handler. If it is not clearly
   shorter, stop here.
3. **Engine version** only when a program is limited by the library's speed or
   by having to list its predicates. That needs its own page, starting with the
   reference engine.

[proto]: prototypes/2026-12-17-delimited.nprolog
