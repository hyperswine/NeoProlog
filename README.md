# Infera v2

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/brand/i4c-lockup-dark.svg">
  <img src="assets/brand/i4c-lockup-light.svg" alt="Infera Recursive Spiral wordmark" width="245">
</picture>

[Brand assets](assets/brand/README.md)

A Prolog-inspired logic programming language implemented in Haskell, with
declared or inferred **sorts, modes and determinism**, **indexing** and
**tabling** on by default, **cut / if-then-else**, a simple **CLP(Z)** solver,
DCGs, and a hash-addressed **module system**.

The previous engine lives on the `v1` branch (tag `v1.0.0`).

## Install

On Apple Silicon with macOS 15 or newer, install the prebuilt release from
the shared [Homebrew tap](https://github.com/hyperswine/homebrew-tap):

```
brew install hyperswine/tap/infera
infera --version
```

This downloads a checksum-verified binary; GHC, Cabal and a source checkout are
not required. Examples and their module map are installed together under
`$(brew --prefix)/share/infera`: run them from that directory, or copy it into
a writable project. Your own module registrations and REPL history stay in
your project directory. Release archives and the editor VSIX are also available
from [GitHub releases](https://github.com/hyperswine/infera/releases).

To develop Infera itself from a checkout, use GHC and cabal-install (for example via
[ghcup](https://www.haskell.org/ghcup/)):

```
cabal build
cabal test
cabal install            # puts `infera` in ~/.cabal/bin or ~/.local/bin
```

If linking fails on macOS with `tapi error: malformed file ... unknown
architecture`, your Command Line Tools SDK is newer than the linker Xcode
selects; build with `DEVELOPER_DIR=/Library/Developer/CommandLineTools`.

## Usage

```
infera run FILE [ARGS...]     # call `main Args`; everything after FILE goes to the program
infera query FILE [GOAL]      # run the file's inline queries, or GOAL
infera check FILE...          # parse and analyse files, report problems, run nothing
infera trace FILE [GOAL]      # like query, with Call/Exit/Redo/Fail events on stderr
infera repl [FILE]            # the interactive prompt
infera help [COMMAND]         # usage of every command, or of one
infera --version
```

`query` and `check` take `--json`; `query` takes `--limit N` (stop after N
answers); `check --json --stdin PATH [--buffer SOURCE SNAPSHOT]...` checks an
unsaved buffer for editors. Every command takes `--memory SIZE` (such as
`512M` or `4G`; the default is three quarters of physical memory) and
`--max-depth N`. Options may come before or after the file, except for `run`,
where everything after the file belongs to the program. Answers go to stdout;
diagnostics, errors and trace events go to stderr.

| Exit status | Meaning |
| --- | --- |
| 0 | success: `main` succeeded, the goal has an answer, `check` found no errors |
| 1 | a negative result: `main` failed, the goal has no answer (or only undefined ones), `check` found errors |
| 2 | no result: wrong usage, an unreadable file, a load error, a fault, or a search stopped by a limit |
| N | `halt N` |

`query FILE` without a goal exits 0 when every query ran, whatever the answers.

`check` resolves imports and checks undefined predicates, call arities,
declarations without matching clauses, and literal arguments that conflict
with every declared signature. Clauses for a builtin's name and arity, such
as a user-defined `is/2` or `findall/3`, are an error (`builtin-redefined`)
that asks for a rename. Singleton variables (`singleton-variable`),
conflicting flags (`conflicting-flags`) and unreachable clause heads
(`head-sort-mismatch`) produce warnings. Variables used once
in an inline query are answer variables and are not reported as singletons.
Errors exit 1; warnings alone exit 0. Informational performance suggestions
also leave the exit status unchanged:

| code | opportunity |
| --- | --- |
| `perf-non-tail-recursion` | a self-recursive call has work after it |
| `perf-labeling-before-constraints` | later constraints could prune variables before enumeration |
| `perf-unbounded-labeling` | fresh labeled variables lack preceding finite bounds |
| `perf-unselective-index` | clauses share the same index key in every argument |

These are conservative source checks, with no timing estimate or automatic
rewrite. They suggest changes only when the relevant pattern can be identified;
preserving answers, order and declared contracts remains the programmer's job.
Checks do not execute inline queries or prove runtime mode/determinism
contracts. Dynamic call targets remain runtime checks.

JSON output is `{diagnostics: [...], predicates: [...]}` on stdout.
Diagnostics contain `{file, severity, code, message, range}`; predicate facts
include a recursion verdict, its conditions and the reason for `unsafe`. Ranges use zero-based lines and UTF-16 character offsets, with an
exclusive end. Performance suggestions identify the recursive call, labeling
name or first clause head precisely when the source site is unambiguous.
Ambiguous sites and other semantic diagnostics retain the containing clause,
declaration or query range; parse errors identify the offending position. Imported diagnostics
retain their own source file. Human-readable diagnostics go to stderr.

`--stdin FILE` checks an unsaved buffer without writing `FILE`; its path supplies
the import context and diagnostic identity. Optional `--buffer SOURCE SNAPSHOT`
arguments supply unsaved dependency snapshots, preserving each original source
path. These checks use the same parser, import resolver and diagnostics as disk
checks.

REPL: clauses end with `.`, queries with `?`.  Commands: `:load <file>`,
`:reload`, `:sig [pred]` (declared and inferred signatures), `:preds`,
`:trace <query?>`, `:quit`.

```
cabal run infera -- repl examples/stdlib.infera
```

`:trace member X [a, b]?` traces one REPL query. The CLI equivalent is
`infera trace examples/stdlib.infera "member X [a, b]"`; omitting the goal
runs the file's inline queries. Events go to stderr and ordinary answers
and output go to stdout. Runtime errors and incomplete searches exit 2.
Events include `Call`, `Exit`, `Redo`, `Fail`, `Cut` and `Exception`, with
activation frames and original source positions. Imported predicates retain
their file identities; generated DCG/control code and ambiguous equal source
occurrences fall back to the owning clause span. Table producer bodies also
retain their source positions and enclosing frames.

Tracing is opt-in and delivers events in batches at each public answer or
completion. A long search can accumulate a large batch and logical tail-return
metadata before yielding; this is an execution-event hook, not a live
single-step debugger. Trace buffers and deliberately retained continuations
are excluded from ordinary tail-loop residency measurements.

## Syntax

Mostly unchanged from v1:

```prolog
# comment
append [] L L.
append [H | T] L [H | R] <- append T L R.      # clause
greeting -> [hello], name.                     # DCG rule; { Goal } embeds a goal
> append X Y [1, 2]?                           # inline query, run on load
<- import "std/dcg".                           # directive: dcg.number is now callable
```

Terms: `atom`, `Var`, `_`, `42`, `1.5`, `'c'`, `"str"`, `f X (g Y)`, `[1, 2 | T]`,
`X :: Xs`.  Operators: `+ - * / % ^`, comparisons `< > <= >=`, `=` (unify),
`==` (structural equality), `!=` (delayed disequality), `is`, and the CLP(Z)
operators below.  Bodies may use `,`, `;`, `->` and `!`:

```prolog
sign N S <- (N > 0 -> S = pos ; N < 0 -> S = neg ; S = zero).
first X <- member X [a, b, c], !.
```

Builtins: `true fail not once call phrase findall forall minimize`,
dynamic facts `assert retract retractall`, debugging `note`, text `text`,
DCG helpers `seq wr nl sp fmt padl padr`,
type checks `var nonvar ground is_int is_float is_num is_str is_atom is_char is_list`,
strings `str_concat str_length str_chars str_atom str_num str_upper str_lower`.

Ground arithmetic in a call argument is evaluated before head matching only
where the callee expects a number: an argument position that every declaration
gives the sort `int`, `float` or `num`, or, for an undeclared predicate, a
position whose inferred sort is numeric (`:sig` shows it). So `fact (N - 1) R`
calls `fact 4 R`, while `deriv (plus X 1) D` receives the structure. The
arithmetic contexts `is`, comparisons and the CLP(Z) operators always
evaluate. Unification, `==`, `write` and printed answers never do: `X = 1 + 2`
answers `X = 1 + 2`.

The evaluated functors are `plus minus mul div mod ^ neg abs min max`; the
operators `+ - * / % ^` are the same functors as `plus minus mul div mod ^`.
Evaluation also applies to a structure passed through a variable into a numeric
argument. Symbolic programs may use these functors freely as data in
non-numeric positions; `infera check` warns (`arith-functor-as-data`) when a
clause head matches on one in a numeric position, where it could never match a
ground argument. See [GENERAL-PURPOSE, Step 0](docs/2026-11-15-GENERAL-PURPOSE.md#step-0-arithmetic-functors-as-data).

## Declarations

```prolog
mypred : semidet (int: <=) (int: <=>) (str: =>).
```

| part | values |
| --- | --- |
| determinism | `det` (exactly one), `semidet` (at most one), `multi` (at least one), `nondet` |
| sort | `int float num str char atom any`, `list <sort>` |
| mode | `<=` input: ground at call, `=>` output: ground after, `<=>` no requirement |
| flags | `table notable index noindex unsafe dynamic` |

Bare modes are allowed (`f : det <= =>.`), a bare sort means `<=>`, and a
declaration with only flags (`nat : notable.`) applies to every arity of the
name.  Several declarations of one predicate are alternative modes; the first
whose inputs are ground is used.

Declared signatures are **enforced**: an unground input or a sort mismatch is
a runtime error, `det`/`multi` predicates that fail raise a determinism error,
and `det`/`semidet` predicates commit to their first solution.

### Inference

Undeclared predicates get the most general signature (`any`, `<=>`,
`nondet`) unless analysis can do better.  `:sig` shows the result:

```
length/2
  inferred: length : semidet (list any: <=>) (num: =>).   # semidet when argument(s) 1 ground
```

* **Sorts** come from head patterns, literals, arithmetic, string builtins and
  the sorts of called predicates, using bounded evidence propagation.
* **Modes**: `<=` is a conservative grounding prerequisite; `=>` promises
  grounding after success under the inferred prerequisites. Branches retain
  only common guarantees. Constraints on an unknown variable do not imply
  grounding. Input and output analyses run to convergence; input hints may
  overestimate prerequisites of predicates used in several relational modes.
* **Determinism**: `semidet` when clauses are pairwise exclusive (distinct
  principal functors, complementary guards such as `A >= B` / `B > A`, or a
  literal against a guard like `0` / `N > 0`, or cuts) and every body is at
  most semidet.  The exclusivity may depend on some arguments being ground;
  those positions are recorded and checked at call time.

Inferred signatures are advisory: they never raise errors.  The engine only
uses an inferred `semidet` to drop choice points, and only when the recorded
positions are ground in the actual call.  Everything else falls back to plain
backtracking.

Declaration alternatives are analysed in runtime selection order: every mode
that could precede the first definitely eligible mode contributes to the
guarantee. Guard proofs require shared operands to be ground before the call,
including calls with aliased arguments. Term identity (`==`, `!=`) is analysed
separately from numeric or lexical ordering. No NaN reaches a comparison: a
float operation whose result is not a number (infinity minus infinity, zero
times infinity, a negative base to a fractional power) is an arithmetic error,
as division by zero is. Infinities are numbers.

## Engine

* Predicates are keyed by name **and arity**.  Calls to undefined predicates
  are errors.
* **Indexing**: every argument position is indexed on its principal functor;
  a call only tries clauses compatible with its bound arguments.  Disable with
  `noindex` or `<- noindex.`.
* **Tabling** (linear tabling with fixpoint iteration) memoises calls by
  variant. **The rule, frozen in 3.x:** a predicate is tabled when it is
  recursive, pure (no output, directly or through calls), carries neither
  `table` nor `notable` (nor a file default), and the 3.0 termination prover
  finds no measure for it ([total recursion](docs/2026-11-16-TOTAL-RECURSION.md):
  structural descent, bounded integer counters, lexicographic descent, mutual
  size-change). Finite-domain Datalog recursion remains tabled. A later prover
  may improve diagnostics but not this choice, since tabling removes repeated
  answers. `check --json` gives each predicate's `tabled`, and `:sig` in the
  REPL shows it. Force memoisation with
  `table` (for example `fib : table.`), or disable it with `notable` /
  `<- notable.`. Untabled finite searches preserve duplicate answers;
  explicit tables deduplicate them. An infinite generator needs `notable`
  because a table collects its entire answer set before returning. Calls
  involving constrained variables are never tabled.
* **Negation through recursion** has the well-founded semantics. A goal
  that depends on its own negation (`r <- not r.`, or a drawn position in
  `win X <- move X Y, not (win Y).`) is neither true nor false: its answer is
  printed as `undefined.` or with ` (undefined)` after the bindings, and
  goals built on it are undefined too. Negation that does not pass through
  its own definition is two-valued as before. Programs that need this run on
  the reference engine. See
  [docs/2026-12-08-WELL-FOUNDED.md](docs/2026-12-08-WELL-FOUNDED.md) and
  `examples/win_game.infera`.
* **Cut** uses explicit choice-stack barriers. It is transparent through `,`,
  `;` and the selected arm of `->`; `call`, `not`, `once`, `findall` and an
  if-then-else condition have isolated cut scopes. The public lazy search
  stream retains compatible foreign-owner markers.
* Queries are pure. Output and file reads are effects of `io` predicates,
  which `infera run` starts; `note T` writes `T` to stderr at once, for
  debugging, and is not part of any answer.

## Effects and pure IO

There is one way to do IO: effect grammars in `io` predicates, started by
`infera run` (which calls `main`) or by `:do GOAL` in the REPL. Queries are
pure, so `infera query` can change nothing; a query that calls an effect or an
`io` predicate is an `effect-in-query` error. `write`, `print`, `writeln`, `nl`
as a goal, `emit` and `read_file` were removed in 3.0, and each is reported
with its replacement.

Predicates are otherwise pure unless declared `unsafe`. A clause of a
predicate that is not `unsafe` may not use `assert`/`retract`/`retractall` or
cut, and may not call an effectful unsafe predicate; the program is rejected
at load time with an `unsafe-call` error naming the fix. Queries may use them:
dynamic facts are reset for each query.

`partial` acknowledges recursion the checker cannot prove total
(`collatz : partial.`); `unsafe` does not. `partial-recursion` is a warning
and does not prevent loading; it propagates through calls without a proven
terminating mode. `partial` does not make callers effectful, and an `io`
predicate needs no `partial`. `nonterminating-mode` is information at calls
outside the verified ground/integer modes, and `unnecessary-unsafe` and
`unnecessary-partial` suggest removing redundant markers. The language server
shows verdicts on hover and offers marker quick fixes. See
[total recursion inference](docs/2026-11-16-TOTAL-RECURSION.md) for supported
proofs and conservative limits.

Text is produced and consumed with DCGs, so a report is a grammar for its own
output and effects stay at the edges:

```prolog
report Rows -> "name      score", nl, rows Rows.
rows [] -> [].
rows [row N S | Rs] -> padr N 8, padl S 7, nl, rows Rs.
line [row N S] -> seq Cs, " ", wr S, { str_chars NS Cs, str_atom NS N }.

> text (report [row alice 3, row bob 12]) S?        # a grammar's text, as a string
> phrase (line R) "alice 3"?                        # parse a string, purely

main : io.
main _ -> say (report [row alice 3, row bob 12]),   # print it
  phrase_from_file (file_rows Rows) "scores.txt".   # parse a file
```

DCG helpers: `"literal"`, `seq Xs`, `wr Term`, `nl`, `sp`,
`fmt "~w ~d ~s ~a ~n" Args`, `padl Term Width`, `padr Term Width`.

The [general-purpose runtime](docs/2026-11-15-GENERAL-PURPOSE-IMPLEMENTATION.md)
adds shipped `std/` modules, an optional prelude, `infera run FILE [ARGS...]`,
linear effect grammars, file/string/socket handles and attributed variables.
Examples include `wc`, a small Lisp REPL, HTTP and chat, type inference,
Datalog and watched-literal SAT. See the report for precise interfaces and
local qualification limits.

[`json_relation.infera`](examples/json_relation.infera) demonstrates one
`json Text Value` relation used to parse, generate, validate, extract a field
by unification, and generate a finite family of documents. Run it with
`infera query examples/json_relation.infera`.

[`8bitcpu.infera`](examples/8bitcpu.infera) demonstrates finite formal
verification: 20 counterexample-based checks of an 8-bit CPU, relational ALU
contracts, a countdown ranking invariant and deliberately broken instructions.
Run `infera examples/8bitcpu.infera`; the
[CPU verification tutorial](docs/2026-11-17-CPU-VERIFICATION.md) states the
exact domains and explains what each proof establishes.

The [term toolkit](docs/2026-11-15-TERM-TOOLKIT.md) provides `functor`, `arg`,
`univ`, `copy_term`, `term_variables`, `compare` and `clause`, with fresh clause
reflection for meta-interpreters. Structural requests on lists, zero-arity
terms and invalid constructions raise runtime errors. See
[`meta_vanilla.infera`](examples/meta_vanilla.infera) and
[`meta_cost.infera`](examples/meta_cost.infera).

Other builtins: `term_str`, `str_lines`, `char_code`; comparisons order characters,
strings and atoms as well as numbers.  The pure API’s legacy file helpers
preload literal paths; effect grammars accept paths computed at runtime.

Dynamic facts: `seen : dynamic.` declares a predicate with no clauses whose
facts are added with `assert (seen X)` and removed with `retract`/`retractall`
from an `unsafe` predicate.  They live in the solver state, so they are
undone on backtracking.  See `examples/io.infera`.

## CLP(Z)

```prolog
X in 1..9            # also [X, Y] in 0..sup ; inf / sup for open bounds
A #= B  A #!= B  A #< B  A #> B  A #<= B  A #>= B
all_different Xs
reify (A #<= B) Truth # Truth is 0 or 1, equivalent to the relation
label Xs             # enumerate, smallest domain first
minimize Cost (label Xs) # one minimum, with branch-and-bound pruning
minimize Cost Goal   # one minimum of a finite goal's answers
```

Interval domains with holes and bounds propagation for linear constraints.
Changed variables wake their dependent constraints, and list domains are posted
as a batch. Linear sums use aggregate bounds instead of rescanning the sum for
each variable. An equality between two variables with unit coefficients
(`Y #= X + 2`, `Y #= 7 - X`) is domain-consistent: a hole on either side is
removed from the other, so a model that names derived quantities with
auxiliary variables prunes as well as one that posts the relation directly.
Other non-linear constraints wait until they become linear or ground. Residual
domains and constraints are shown in answers (`X in 4..5`, `X + Y #= 10`).
See `examples/v2_clp.infera` (SEND + MORE = MONEY, N-queens).

`all_different` is a global constraint: fixed values are excluded from other
variables, and bounded Hall-interval and matching checks detect impossible
groups and prune unsupported values. Large domains retain cheaper propagation.
Stronger pruning can change the order of labeled solutions.
`reify Relation Truth` supports all six CLP comparisons; either the relation or
its Boolean truth can constrain the other. `D #= abs Expr` propagates bounds
when `D` and `Expr` are linear expressions, retaining the absolute-value
relation while its sign is unknown.

### Constraint libraries

Further solvers are standard modules, imported like any other:

```prolog
<- import "std/clpz".     # global constraints
<- import "std/clpb".     # Boolean constraints on 0/1 variables
<- import "std/clpq".     # exact linear constraints over the rationals

> [X, Y, Z] in 0..5, clpz.sum [X, Y, Z] 12, X #> Y, Y #> Z, label [X, Y, Z]?
X = 5, Y = 4, Z = 3
> clpb.sat (or A B), clpb.sat (not A), clpb.bool_label [A, B]?
A = 0, B = 1
> clpb.sat_count (or A (and B C)) N?
N = 5
> [X, Y] in 0..10, X #>= 4, clpq.lin (X + Y = 7), clpq.lin_max Y M?
M = 3, X in 4..10, Y in 0..10, clpq.lin (X = -1 * Y + 7), clpq.lin (Y >= 0), clpq.lin (Y <= 3)
```

| module | predicates |
| --- | --- |
| `std/clpz` | `sum Xs E`, `element I Xs V` (counting from 1), `cumulative Tasks Limit` with `task Start Duration Use`; `all_different` stays a builtin |
| `std/bdd` | decision diagrams as values: `bdd_new`, `bdd_var`, `bdd_ite`, `bdd_formula`, `bdd_count`, `bdd_weight`, `bdd_model` |
| `std/clpb` | `sat F`, `taut F T` (1 if `F` follows, 0 if `not F` does), `sat_count F N`, `bool_label Vs`; formulas use `and or not xor iff` |
| `std/clpq` | `lin C` posts `= != < <= > >=` between linear expressions; `lin_entailed C`, `lin_min E V`, `lin_max E V`, `rat_float Q F`. Values are integers or `rat N D` |
| `std/delimited` | `reset Goal Ball K`, `shift Ball`, `resume K`, `run Goal`, for pure code |

CLP(Z) domains are attributes of the built-in module `clpz`: `get_attr X clpz
D` gives `D = 1 .. 5`, and a library can define `domain_hook` to learn when
CLP(Z) narrows one of its variables. `std/clpq` uses it, as above: CLP(Z)
bounds become `lin` bounds, and `lin` fails when it forces a fraction on a
CLP(Z) variable. Give such variables their domain before `lin` sees them. See `examples/mortgage.infera`,
`blending.infera` and `circuit_equiv.infera`.

### Optimisation

```prolog
> [X, Y] in 0..10, X + Y #>= 7, Cost #= 2 * X + Y,
  minimize Cost (label [X, Y])?
# X = 0, Y = 7, Cost = 7
```

`minimize Cost (label Vars)` is branch and bound: it propagates a strict cost
bound after each improved answer. `Vars` must be a proper list of integers or variables with finite
domains, and `Cost` must become a ground integer at each complete assignment.
It returns one optimum and retains the first encountered on ties. Variable
selection remains smallest-domain-first; pruning may change which tied
assignment is encountered first.

For any other goal, `minimize Cost Goal` scans a finite search
and retains only its best answer, including that answer's bindings and output.
It does not prune the search and requires a ground integer cost in every
answer. Ties keep the first answer; no answers means failure. Cuts inside
`Goal` are local. Errors or an incomplete search produce no claimed optimum.
The breadboard placer posts a constrained score before
`minimize Cost (label Vars)`, so incumbent bounds prune partial placements while
preserving its jumper/window priorities. The original ground score and ordinary
placement enumerator remain available for exhaustive comparisons.

### Minefield generation

`examples/minesweeper.infera` generates binary grids with an exact bomb count
and limits on every overlapping rectangular window. It uses the existing
CLP(Z) solver; no new builtins are required.

```sh
infera query examples/minesweeper.infera
```

```prolog
# Width 10, height 10, exactly 50 bombs, at most 2 in every 2x2 window:
> once (mines 10 10 50 2 Grid)?

# Change search order with a reproducible integer seed and print * / . cells:
> show_seeded 10 10 50 [window 2 2 2] 42?

# Combine limits: at most 2 per 2x2 and at most 3 per 3x3:
> once (minefield_seed 8 6 12 [window 2 2 2, window 3 3 3] 42 Grid)?
```

`minefield Width Height Bombs Rules Grid` enumerates valid grids; wrap it in
`once` to get one. `minefield_seed` adds a seed before `Grid` to permute search
order. A grid contains `Height` rows of `Width` values (`1` bomb, `0` clear).
Incompatible requirements return no answers. A window larger than the board
has no matching region, so its rule is vacuous. Disjoint tile counts strengthen
propagation without changing the solution set, including partial edge tiles.

Seeded generation is reproducible, rather than uniform random sampling. A
2x2 cap still allows long stripes; add larger windows to restrict those.
Small-board properties compare all solutions against independent exhaustive
enumeration, with acceptance checks for the 10x10 / 50-bomb case.

## Examples

Classic problems, each in one commented file whose inline queries print the
results (`infera query examples/queens.infera`):

| file | problem | technique |
| --- | --- | --- |
| `queens.infera` | N-queens three ways, solution counts, symmetry classes | generate and test, early pruning, CLP(Z) |
| `blocks.infera` | blocks world: shortest plans, the Sussman anomaly, every reachable state | breadth-first search, tabling over a cyclic graph |
| `timetable.infera` | a school week of teachers, courses, rooms and students | search plus CLP(Z) with reification; rules rechecked as queries |
| `stable_matching.infera` | Gale-Shapley pairing, all stable pairings, electives with seats | list algorithms, a theorem checked on an instance |
| `database_access.infera` | readers and writers sharing a database, four protocols | tabling as a model checker, shortest failing runs, fair loops |
| `win_game.infera` | won, lost and drawn positions; the barber paradox | negation through recursion, the well-founded semantics |
| `three_valued.infera` | undefined answers through rules, conjunction, disjunction, negation and `findall` | how the three truth values combine |
| `coroutines.infera` | `freeze`, `when`, `dif`; map colouring with the tests posted first | suspended goals from `std/coroutine` |
| `theorem_prover.infera` | first-order theorems by refutation | a leanTAP tableau, sound unification, iterative deepening |
| `probabilistic.infera` | the probability of a path over uncertain edges | a ProbLog-style interpreter: explanations, then worlds |
| `program_induction.infera` | learning grandparent and ancestor from examples | Metagol-style meta-interpretive learning with metarules |
| `backwards_interpreter.infera` | programs with a given value; programming by example | a relational interpreter run backwards |
| `partial_evaluation.infera` | specialising append and power to known input | unfolding with `clause` |
| `logical_form.infera` | sentences to logic, and their truth in a model | a grammar that builds meanings, as in CHAT-80 |
| `sudoku4.infera` | 4x4 Sudoku, unique clues, contradictions, all 288 grids | CLP(Z), global distinctness, separate model and labeling |
| `river_crossing.infera` | wolf, goat and cabbage; both shortest safe plans | bounded search, iterative deepening, plan replay |
| `job_shop.infera` | three jobs sharing a cutter and drill | precedence, reified non-overlap, minimum makespan |
| `route_planning.infera` | courier routes with road closures and cycles | tabled reachability, simple paths, minimum travel cost |
| `supply_packing.infera` | emergency supplies with stock, weight and money limits | bounded knapsack, integer optimization, ground accounting |
| `mortgage.infera` | repayment, principal or balance of a loan, in any direction | exact rationals with `std/clpq` |
| `blending.infera` | the cheapest blend that meets its requirements | linear optimisation with `std/clpq` |
| `circuit_equiv.infera` | two 4-bit adders proved equal, and a faulty one's counterexample | Boolean constraints with `std/clpb` |

The last five examples keep facts, pure models, search and DCG reports separate.
Constraints precede labeling; negation in graph searches sees ground states.
Contracts on optimizer entry points describe ground inputs and outputs, while
constraint-model predicates retain relational arguments. Each file runs on its
own and includes an impossible or boundary case.

`python3 test/example_programs.py "$(cabal list-bin exe:infera --enable-optimization=2)" --all-modes`
checks their solutions with independent Python models in all four JIT/stream
configurations. Their inline queries also enter the Haskell parity suite,
including forced collection. Loaded-query performance cases are
`example-sudoku4`, `example-river`, `example-job-shop`, `example-routes` and
`example-packing` in `bench:core-major`; for example:

```sh
cabal run bench:core-major --enable-optimization=2 -- --case example-job-shop --batch 100 +RTS -T -RTS
```

## Modules

Every file is a namespace. An import names a standard module or another file,
relative to the importing file and without its extension; its predicates are
then called with the namespace in front, joined by a full stop:

```prolog
<- import "std/dcg".
<- import "./lib/shapes".             # lib/shapes.infera next to this file
<- import "./other/shapes" as other.  # choose the name when two would clash

number <- alias dcg.number.           # write number for dcg.number in this file

main <- shapes.area (rect 2 3) A, phrase (number N) "1.5", other.sides S.
```

- Everything a file defines can be called from a file that imports it. There
  is no export list and no configuration file.
- An alias is resolved when the file loads, covers every arity of the name and
  applies only to the file that declares it. Defining the aliased name in the
  same file is an error.
- Inside a file, a bare name means, in order: that file's own predicate, one
  of its aliases, a predicate of the prelude (`std/list`, `std/order`,
  `std/aggregate`, unless the file says `<- noprelude.`), or a builtin. This
  holds wherever the name is written, also as data: `maplist double Xs` finds
  the `double` of the file it is written in.
- So a library always calls its own definitions. A program that defines
  `append` replaces the name in that program only; `dcg.number` still uses the
  library's `append`. Write `list.append` to reach the library's.
- Imports are not transitive: a file calls only the namespaces it imports.
  Cycles are allowed, and each file loads once.
- Inline queries of an imported file do not run.
- Defining a builtin is an error (`builtin-redefined`).
- A qualified head whose namespace the file does not import names itself,
  which is how attribute hooks are written: `boolean.attr_unify_hook`.

## Editor support

[lsp/](lsp) contains a VS Code extension with a language server: semantic
highlighting, hover (built-ins, declared signatures), go to definition and
references (including `shapes.area` calls into imported files), completion,
document symbols, and diagnostics (undefined predicates, arity mismatches,
declaration problems, singleton variables and parser errors). All validation
comes from the compiler through `infera check --json --stdin`; open, edited and
saved buffers use the same messages, codes, severities and source ranges.
Only the changed buffer and its transitive importers are scheduled for checks.
Unchanged source, dependency and module-map contents reuse cached compiler
diagnostics; duplicate saves and watcher events do not rerun the compiler.
Only relevant unsaved imports are included, and outdated checks are cancelled.
CLP operators such as `#=`, `#!=` and `#<=` provide hover documentation with
propagation behavior and executable examples. Untitled
buffers use the workspace as their import context. `infera.checkOnChange`
controls live checks (enabled by default); `infera.checkOnSave` controls checks
on save. A missing or incompatible compiler produces an explicit availability
warning; navigation and highlighting continue without a separate validator.

Extension version **2.0.4** includes dependency-aware diagnostic caching and
detailed CLP operator hovers. The compiler's four `perf-*` suggestions appear
as informational diagnostics, using the editor's theme colors.
`infera.performanceHints` is enabled by default; disabling it hides performance
suggestions while retaining correctness diagnostics. Declared `unsafe` and
`dynamic` predicates receive semantic underlines at declarations, clause heads
and resolved calls, including imported live buffers and statically known
`call`/`phrase` targets. Effectful built-ins are also underlined. Overloads are
distinguished by arity, and comments, strings and data atoms are excluded.
Themes and user settings can override the underline styles; the markers
describe effects and declarations without adding warnings for intentional use.

```
cd lsp && npm install && npm run install-extension
```

## Engine and documentation

Normal CLI and REPL queries run on the core resolution engine: compiled head
and body plans, tagged heap cells, argument registers, a conditional trail,
explicit continuations and compacting collection, and it handles attributed
variables. The reference engine, a plain lazy-list resolver, runs programs
that need the well-founded semantics (negation through tabled recursion) and
traced queries. The tests compare the two.

Start with the [documentation index](docs/README.md) or the
[current engine guide](docs/2026-10-17-ENGINE.md). The
[performance overview](docs/2026-10-15-PERFORMANCE.md) links to checked results,
dated reports and raw measurements. The
[engine roadmap](docs/2026-10-16-ENGINE-ROADMAP.md) records the plan behind an
earlier machine, which 3.0 removed.

## Layout

```
src/Infera/Syntax.hs    terms, declarations, parser, printer
src/Infera/Unify.hs     substitutions, unification, renaming
src/Infera/Arith.hs     numeric evaluation
src/Infera/CLP.hs       domains, linear constraints, propagation
src/Infera/Program.hs   predicate table, indexes, signatures, flags
src/Infera/Infer.hs     sort / mode / determinism / recursion analysis
src/Infera/Diagnostic.hs source-aware compiler diagnostics and JSON output
src/Infera/Engine.hs    chooses the engine for a query
src/Infera/Core.hs      the core engine: entry points; the rest is in src/Infera/Core/
src/Infera/Engine/Reference.hs reference engine, tracing and the shared result types
src/Infera/Trace.hs     trace events and clause sources
src/Infera/Module.hs    loading files, imports by path
src/Infera/Standard.hs  embedded std modules and the linker (namespaces, aliases)
src/Infera/Repl.hs      interactive loop
test/InferaTest.hs      hedgehog test suite
test/CorrectnessTest.hs generated correctness tests with independent models
test/InferenceTest.hs   inferred pruning compared with unpruned execution
test/CoreTest.hs        both engines over test/core and the examples
test/Parity*Test.hs     generated programs and queries compared between the engines
test/TraceTest.hs       trace events, source locations, frames and cut boundaries
test/PerformanceDiagnosticTest.hs generated performance-advice models and precise source locations
examples/               stdlib, v2_decls, v2_clp, v2_tabling, breadboard (CLP placer), jumpman (one rule set: verify / solve / play / generate), the classics above, ...
bench/                  engine benchmarks (infera vs swipl vs scryer)
docs/README.md          documentation index
docs/                   dated design notes and reports, indexed in docs/README.md
docs/data/              raw JSONL and TSV benchmark records
docs/website/           published language/tooling reference
docs/dash/              Dash docset builder and feed
lsp/                    VS Code extension and language server
```

## Validation

CI is configured to build and test on Linux and macOS with GHC 9.8.2 and Node 22. It runs the
Haskell properties, editor and language-server integration tests, and real CLI
diagnostic checks. Optimisation properties compare generated finite problems
against exhaustive search; breadboard acceptance compares complete placements
and costs for `rc`, `div`, and `tri` with the previous exhaustive implementation.

The generated correctness properties run 300 cases each with structural
shrinking and coverage checks. Independent Haskell models check unification,
finite CLP solutions and both optimisers, tabled graph reachability, ordered
fact indexing, arithmetic, and diagnostic arities, sorts and UTF-16 locations.
It also exercises recursive term round trips, variable aliases, constraint
ordering, domain holes, integers beyond machine size, and minimum-cost ties
with output. Fixed regressions cover character and string escaping.

Inference tests compare ordered answers (including duplicates and residual
constraints), output, errors and exhaustion against the same loaded program
with only inferred pruning disabled. Declared commitments, indexes and tabling
remain identical. Generated programs vary guards, mixed literal types, nested
and aliased heads, declaration alternatives, long dependencies, controls and
cuts; positive controls keep useful conditional semidet optimisations enabled.

Core acceptance compares ordered answers, output, errors and exhaustion
against the reference engine, and replays
fixtures with frequent collection. Dedicated regressions cover declared tail
recursion and collection workspace growth. The
[reverse report](docs/2026-10-17-ENGINE-REVERSE.md) records
the completed 391-property suite, all 296 example/parity queries, 61 LSP tests
and 34 benchmark-harness tests.

```sh
cabal build all
cabal test --test-show-details=direct
npm ci --prefix lsp
INFERA_BIN="$(cabal list-bin exe:infera)" npm test --prefix lsp
python3 test/cli.py "$(cabal list-bin exe:infera)"
python3 -m unittest discover -s test -p '*bench_harness_test.py'
```

The engine benchmark harness checks successful execution and independent expected
results for naive reverse, a counting loop, untabled Fibonacci and 8 queens.
Every warmup is validated; timed runs report medians and individual samples.
Errors, wrong answers, missing completion markers and timeouts exit nonzero
without a timing result for the failed case. Engine processes run in temporary
directories, and executable paths are passed directly without a shell.

```sh
INFERA_BIN="$(cabal list-bin exe:infera)" sh bench/run.sh --runs 3 --warmup 1 --timeout 30
# Select an engine/workload or emit JSON Lines:
sh bench/run.sh --engine infera --case fib --json
```

Without `--engine`, the runner includes installed SWI-Prolog and Scryer engines.
Explicitly requesting an unavailable engine is an error. `--binary` overrides
the Infera executable; `SWIPL_BIN` and `SCRYER_BIN` override comparison binaries.
JSON records include workload hashes, executable paths, runner information and
the Infera RTS options. Timings include CLI startup/loading/output; record build
revision and compiler flags alongside any baseline. Ordinary CI runs harness
failure tests and a checked smoke workload, with no noisy timing threshold.

Performance tests compare the constraint store with a frozen full-scan reference,
and eligible delta tabling with ordered observations from the general evaluator.
Breadboard scoring and optima have independent arithmetic and exhaustive models.
Run `python3 test/bench.py "$(cabal list-bin exe:infera)"` for validated local
timings; see [benchmark results and scope](docs/2026-10-15-PERFORMANCE.md). Timing thresholds
are not correctness gates.

Failures print a seed and shrink path. To replay a counterexample, open
`cabal repl infera-test` and call `replay "PROPERTY NAME" (Seed VALUE GAMMA)
"SHRINK PATH"` with the values from the failure report. Replay is an interactive
debugging aid; use `cabal test` for the suite's pass/fail exit status.
