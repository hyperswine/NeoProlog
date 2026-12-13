# Region memory for Infera

Status: intent, 13 December 2026. The first change is query-owned storage for
values boxed at run time in the Core. Keep the existing term heap, trail and
collector. No source-language changes and no replacement for GHC's GC.

This gives the boxed-value item in the [October optimisation plan][followup]
an ownership boundary, an initial experiment and a rollout.

## Why a region here?

The Core already allocates tagged terms in a [pinned store][store]. On
backtracking, it undoes bindings on the trail and restores the heap top.
During a long-running branch, the [Core collector][run] traces live cells
and compacts them. GHC manages the backing blocks, but neither GHC nor the
Core collector reclaims individual entries in Infera's boxed side table.

Every query gets a new term store. Today, runtime-created big integers,
floats and strings that need boxing are appended to the same program-scoped
table as compiled constants. The cached program can still reach those
entries after their query is gone. Resetting that shared table would also
invalidate constants embedded in code and values used by other live queries.

## Ownership

| Owner | What belongs there | When it can go |
| --- | --- | --- |
| Loaded program | Stable constants and symbols used by shared plans and native code | When the program image and its last user are unreachable |
| Live Core query | Packed cells, trail, runtime boxes, choices and transient search tables | When the last live continuation or query owner goes away |
| Search alternative | The younger suffix of the packed heap and changes on the trail | On rollback; restore older bindings before reusing the suffix |
| Caller of the solver | Materialised answers and other exported values | Independently of the query; GHC traces ordinary Haskell terms |

The region lasts for one query, including a suspended search, rather than
one answer or one call to resume it. A retained lazy stream must remain
valid while another query runs. Materialise values that cross the boundary
as ordinary terms. A bare query-local box index must not enter a shared
plan, program cache or exported answer. A table may keep raw words only
while it belongs to the same query.

## First slice

1. Give each Core store a boxed arena allocated on first use. Route runtime
   boxes there. Keep shared constants and their indices stable. Use disjoint
   references for the two owners and decode them in `Core.Store`. Negative
   indices worked in the prototype; the lifetime contract does not depend
   on that encoding.
2. Keep the immediate-value fast paths unchanged. Audit each tracing,
   comparison, indexing, native bailout and export path that sees a boxed
   word. It must respect the owner or take an existing fallback. A native
   plan must not embed an index from any one invocation.
3. Keep runtime boxes until query end at first. Do not add a box allocation
   mark to the choice stack: a table, aggregate or saved alternative can
   outlast the branch that first made a box. A later slice can also give
   literals created by the per-query compiler a query lifetime. The first
   slice isolates values boxed **during execution**.

Search semantics and the abstract-machine and reference fallbacks stay
unchanged. This slice does not bound memory inside an arbitrarily long
query, guarantee when GHC returns backing memory, or impose an RSS limit.

## Evidence and acceptance

A local Linux x86-64 probe at [5759b3c][baseline] reused one loaded Program
for 10,000 short queries per case. It drained each query, discarded all but
one exported answer, then forced a major GHC GC. The integer fixture
evaluated `2 ^ N` with an immediate input `N`, so the large result was
created during solving rather than parsed as a large literal.

| Workload | New boxes retained by program, stock | Query-local prototype |
| --- | ---: | ---: |
| `2 ^ 20` (immediate integer) | 0 | 0 |
| `2 ^ 256` (boxed integer) | 10,000 | 0 |
| `1.0 / 2` (boxed float) | 10,000 | 0 |

The saved answer remained correct after later queries and GC. These are
retained entries in a controlled probe, not peak RSS or a throughput
measurement. The prototype is not included in this change.

Before shipping:

- Turn the probe into a test that fails on the old implementation. Track
  program-retained boxes, per-query box counts, GHC live bytes after GC and
  total allocation separately. Add generated strings, failing and abandoned
  searches, and a separate control for large query literals.
- Interleave two live queries whose local arenas use the same indices for
  different values. Keep a materialised answer, resume a partially consumed
  stream, and replace the program scope while another query still uses the
  old one. Check exact values.
- Exercise boxed values across rollback, cut, `findall`, table reuse and
  forced Core collection. Compare ordered answers, errors and residual
  constraints with the reference where supported. Run JIT and stream modes
  on and off, including native bailout checks on x86-64 and AArch64.
- Compare immediate-only and boxed workloads on the same host and build.
  The immediate-only case should allocate no boxed arena. Report any material
  throughput or allocation regression before expanding the scope.

## After the first slice

Measure long-lived individual queries separately. If dead local boxes
accumulate there, consider teaching the existing collector to reclaim them
or giving an operation with a proven non-escape boundary a smaller scratch
arena. General region inference, manual `free` and a second collector stay
out of scope unless a measured workload needs them.

[followup]: 2026-10-31-OPTIMIZATION-FOLLOWUP.md#1-reclaim-runtime-boxed-values
[store]: ../src/Infera/Core/Store.hs
[run]: ../src/Infera/Core/Run.hs
[baseline]: https://github.com/hyperswine/NeoProlog/commit/5759b3c885797c6704e46e17be65978e73e3e372
