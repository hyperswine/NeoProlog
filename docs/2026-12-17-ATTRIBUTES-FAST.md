# Attributed variables on the fast engine

Status: proposal, 17 December 2026, planned for [3.0](2026-12-17-V3-PLAN.md). Finishes [Step 5][gp] of the
general-purpose design. The interface (`put_attr`, `get_attr`, `del_attr`,
`attr_unify_hook`, `attribute_goals`) exists and does not change. This page is
about its cost, which decides whether [CLP(Q)](2026-12-17-CLPQ.md) and
[CLP(B)](2026-12-17-CLPB.md) can be libraries.

## The problem

A program that mentions an attribute predicate anywhere, including through an
import, runs every query on the reference engine. `usesAttributes` scans all
loaded clauses, not the ones the query can reach. Measured at 2.7.0 on an
M-series Mac, one core, whole process (start-up is about 0.03 s):

| program | without `std/coroutine` | with the import, never used |
| --- | --- | --- |
| naive reverse, 150 elements | 0.07 s | 0.19 s |
| naive reverse, 300 elements | 0.07 s | 1.04 s |
| naive reverse, 600 elements | 0.08 s | 9.21 s |

The gap is not a constant factor. At 600 elements the reference engine holds
2.3 GB live, and 5.4 s of 8.0 s is garbage collection.

The second cost is waiting variables. `wakeAttributes` walks the whole
attribute map before and after every goal to find variables that became bound:

| suspended variables | 20,000-step loop that touches none of them |
| --- | --- |
| 0 | 0.14 s |
| 100 | 0.71 s |
| 400 | 2.77 s |

A solver keeps every constrained variable suspended, so it pays this always.
The CLP(Q) prototype takes 0.1, 0.9 and 15.5 s for 8, 16 and 32 dense
equations.

## Proposal

### Stage 1: route by reachability

Use the attribute engine only when the query can reach an attribute
predicate in the call graph. `Infera.Stratification` already builds that
graph, with a conservative node for variable goals; reuse it, so there is one
definition of "may call". Imported hooks that nothing can trigger no longer
count.

`infera check` reports the routing as information, like
`well-founded-reference-engine`, naming the predicate that causes it.

*Accept when* the first table's two columns agree within noise, and a query
that reaches `freeze` through a variable goal is still routed.

### Stage 2: wake by binding, not by scanning

Binding a variable that has attributes records it in a pending list on the
solver state; the goal boundary looks only at that list. The set of attributed
variables gives the test at bind time.

This has to cover every path that binds: head unification, `=`, `get_attr`,
and CLP(Z) propagation. The last one works today because of the scan: in
`X in 1..5, freeze X G, X #= 3` the solver binds `X` and `G` runs. A
bind-time implementation must keep that.

Hook order stays as it is now: by variable, then module.

*Accept when* the second table is flat, and hook order on the existing
examples is unchanged.

### Stage 3: find the retention

2.3 GB for a 600-element reverse suggests that the lazy search keeps states it
no longer needs. Profile by retainer before changing anything. The
well-founded semantics also runs on this engine, so a fix helps there too.

*Accept when* maximum residency for the 600-element case is in proportion to
its live terms, or the profile shows why it cannot be.

### Stage 4: attributes in the Core

The Core already has most of what is needed, because CLP(Z) needs it:

| need | existing mechanism |
| --- | --- |
| know that a bound cell matters | the watched-cell set, saved per choice point (`chWatched`) |
| act at the next goal boundary | the pending-constraint check |
| undo on backtracking | the trail and the store mark |
| leave native code safely | the JIT's bailout for constrained variables |

Attributes add a table from cell to `module -> term`, whose values are roots
for the collector and move with it. The goal boundary pushes the hooks as
ordinary goals. A watched cell then carries one of two meanings, constraint or
attribute, and may have both.

The reference engine stays as the parity oracle. The Machine engine does not
get an implementation; it keeps refusing such queries.

*Accept when* the existing attribute, coroutine and SAT tests pass on both
engines with identical answers and order, under forced collection at every
goal boundary, and programs without attributes do not get slower.

### Stage 5: one mechanism for CLP(Z) and attributes

Decided 17 December 2026: CLP(Z) joins the attribute mechanism, as the
original design intended. An earlier draft of this page argued against it.

The *protocol* is shared; the solver is not rewritten. Domains,
propagators and labeling stay native, because an interpreted CLP(Z) would be
far slower. CLP(Z) becomes the built-in module `clpz` behind the same
interface as a library domain:

| part | today | after |
| --- | --- | --- |
| waking | its own pending check, next to the hook scan | one queue, drained at the goal boundary; `clpz` is a native hook |
| reading a domain | not possible from a program | `get_attr V clpz D` gives the domain, for example `1..5` |
| writing a domain | `in`, `#=` and the rest | unchanged; `put_attr` and `del_attr` on `clpz` are refused, since they could contradict the propagators |
| showing residuals | its own printer | `clpz:attribute_goals`, native, with the same text as now |
| learning that a domain narrowed | not possible | a module may define `domain_hook Value V`, queued when `clpz` narrows `V` |

`domain_hook` is what makes the merge useful. Today CLP(Z) and a library meet
only when a variable is bound. With it, CLP(Q) can take integer bounds as they
tighten, and CLP(B) can see that a variable is down to `0..1`.

Rules:

1. **Native first.** At a goal boundary CLP(Z) propagates to its fixpoint, then
   library hooks run in the present order. A hook never sees a domain that is
   only half propagated.
2. **Coalesced.** Narrowing the same variable several times before the boundary
   queues one `domain_hook`, which reads the current domain.
3. **Copying is unchanged.** `copy_term` copies library attributes but not
   CLP(Z) domains. One mechanism makes that difference look odd, but copying a
   domain without its constraints would lose information silently. Changing it
   needs its own page.
4. **Programs with CLP(Z) alone stay on the fast engine.** `clpz` does not count
   as an attribute module for stage 1's routing.

This comes after stage 4: before that, a shared queue would mean moving CLP(Z)
programs to the slow engine.

*Accept when* every CLP(Z) test and example gives the same answers, order and
residual text; the CLP(Z) benchmarks are not slower beyond noise, with native
bailouts unchanged for programs without library attributes; and a small
library domain that uses `domain_hook` agrees with enumeration on random
problems mixing the two.

## Order

Stages 1 and 2 are small, and each is useful alone. Do them first, then the
first stage of CLP(Q), and let its measurements decide how urgent stage 4 is.
Stage 5 follows stage 4.

[gp]: 2026-11-15-GENERAL-PURPOSE.md#step-5-attributed-variables-engine
