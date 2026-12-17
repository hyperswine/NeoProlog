# Isolate the reference interpreter

17 December 2026. Kind: **intent**. This describes a target, not an implemented
change. It follows the [Infera 3.0 plan](2026-12-17-V3-PLAN.md).

## Keep the model, remove the implicit fallback

Keep a private, straightforward reference interpreter as a second way to
check what a query means. Once Core covers the supported language and tracing,
Core should be the only engine that produces normal query results or reports
their errors. The reference interpreter can compare or explain a result when
asked, but it must not finish a production query.

Today [Core](../src/Infera/Core.hs) uses the interpreter for queries requiring
attributed variables or well-founded negation. It can also restart an abandoned
query in the reference engine and skip as many search items as Core already
emitted. That requires both engines to agree on the order and contents of the
prefix. The [Core runner](../src/Infera/Core/Run.hs) also delegates some
individual goals to the interpreter, and the [REPL](../src/Infera/Repl.hs) uses
it for tracing. Moving files alone would leave all three execution dependencies
in place.

## Boundary

- **Core:** owns normal execution, tracing, and the original fault with its
  source location. It does not import the interpreter or rerun a query to
  construct a diagnostic.
- **Reference interpreter:** depends on shared terms, the loaded program and
  the public-facing shape of search results, not on Core's heap, optimizer or
  JIT. Extract neutral types such as search items, answers, output events and
  errors where needed; keep interpreter-specific state private. Avoid sharing
  resolution or search logic merely to make the two engines agree.
- **Comparison harness:** calls the engines independently on the same explicit
  inputs, with fallback disabled on the Core side. The language specification
  decides disagreements. The reference result is evidence, not the definition
  of correctness.

## When to call it

Ordinary `infera check` and editor diagnostics stay static. Tests run both
engines and compare ordered answers (including duplicates), residual constraints,
output events, undefined results, errors and exhaustion as applicable. Compare
observable results, not variable IDs or internal heap layouts.

A developer may explicitly request a bounded reference replay of a small,
pure query to investigate a mismatch or a Core fault. Replay reports alongside
the original diagnostic; it does not replace the error or turn a failure into
success. Limit work as well as answer count: a query may diverge before
producing its first answer. If the limit is hit, report **inconclusive**, not
false or equivalent. Refuse live IO or other externally visible effects before
performing them, including calls reached dynamically. Tests that need to
compare effect handling use an isolated, controlled host. No new CLI option is
committed by this note.

## Migration and acceptance

1. Extract shared result and diagnostic types without changing execution.
   Inventory both query-level fallbacks and goal-level delegation.
2. Move the remaining required behavior to Core: attributed variables and
   coroutine wakeups, well-founded negation, tracing with source locations,
   and the remaining delegated goals. Retain today's compatibility paths
   until their replacements are tested.
3. Run differential tests through a Core-only entry point which reports any
   attempt to delegate or restart. Include ordered duplicate answers,
   residuals and wakeup order, undefined negation, and a fault after at least
   one answer. This prevents a test from comparing the interpreter to itself.
   Add an explicit regression whenever the spec resolves an engine divergence.
4. Remove normal execution's dependency on the interpreter only when the
   supported fixtures and installed CLI checks pass without it. Add a build
   or import check for that separation, and verify that ordinary checking
   and error reporting never invoke replay. Keep the reference implementation
   available to tests and explicit developer diagnostics.

No runtime, syntax, CLI or release behavior changes with this document.
