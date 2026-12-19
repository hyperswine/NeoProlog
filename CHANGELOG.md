# Changelog for Infera

Releases before 3.0 are described on
[GitHub](https://github.com/hyperswine/infera/releases).

## 3.0.0 - unreleased

3.0 freezes the language and the command line. The whole plan is in
[docs/2026-12-17-V3-PLAN.md](docs/2026-12-17-V3-PLAN.md).

### Migrating from 2.x

| 2.x | 3.0 |
| --- | --- |
| `foo.nprolog` | `foo.infera`; 3.x still reads the old name, with a warning |
| `infera FILE` (queries, then the prompt) | `infera query FILE` for the queries, `infera repl FILE` for the prompt |
| `infera` (the prompt) | `infera repl` |
| `infera --trace FILE "goal?"` | `infera trace FILE "goal"` |
| `infera FILE +RTS -M4g -RTS` | `infera query --memory 4G FILE`; `GHCRTS=-M4g` still works |
| `INFERA_MAX_DEPTH=N infera ...` | `infera query --max-depth N ...` |
| `run FILE a +RTS -s` gave `-s` to the runtime | the program receives `+RTS` and `-s` like any other argument |
| a query that failed or faulted in a file exited 0 | exit 1 (no answer) or 2 (no result) when a goal is given; see the table below |
| errors, `false.` and depth messages mixed on stdout | answers and `false.` on stdout, everything else on stderr |
| `.infera_history` in the current folder | `$XDG_STATE_HOME/infera/history` (`~/.local/state/infera/history`) |
| `infera reg mymod.infera`, `neoprolog.conf`, `infera.conf` | nothing: delete the configuration files |
| `<- import "mymod#3f2a...".` | `<- import "./mymod".`, the path relative to the importing file without the extension |
| `mymod:greet X` | `mymod.greet X` (a full stop, no spaces) |
| `<- import "std/str".` then `split S "," P` | `str.split S "," P`, or `split <- alias str.split.` once in the file |
| `freeze`, `when` after importing `std/coroutine` | `coroutine.freeze`, or an alias |
| `false` | `fail` |
| `all_distinct Vs` | `all_different Vs` |
| `labeling Vs` | `label Vs` |
| `labeling [min Cost] Vs` | `minimize Cost (label Vs)`: the same branch and bound |
| `memberchk X L` | `once (member X L)` |
| `dif A B` | `A != B`; with `std/coroutine` loaded it suspends as `dif` did |
| `p : unsafe.` for recursion not proved total | `p : partial.`; `unsafe` is for cut, dynamic facts and output |
| `findall Z G L` gave `L = [Z, Z]` (the caller's variable in every answer) | each answer is a copy: `L = [_0, _1]` |
| `X #= rat 5 2`, `X #= 2.5` stayed as a constraint that could never hold | a sort error: CLP(Z) expects an integer |
| a float result of NaN (`I - I` for an infinite `I`) | an arithmetic error, like division by zero |
| `write T`, `print T`, `writeln T`, `nl` in a predicate | `say (wr T)`, `say nl` in an `io` predicate; `note T` writes to stderr for debugging |
| `> emit (report X)?` | `main` with `say (report X)`, run by `infera run`; or `> text (report X) S?` |
| `read_file "p" S`, `phrase_from_file G "p"` in a query or pure predicate | `open` and `phrase_from`, or `phrase_from_file`, in an `io` predicate |
| a query calling an `io` predicate ran its effects | `effect-in-query` error; `:do GOAL` in the REPL runs it |
| converting by hand | `python3 scripts/convert-to-3.py PATH...` does the mechanical parts |
| `boolean:attr_unify_hook` | `boolean.attr_unify_hook` |
| a module's names reached through another import | import the module where it is used: imports are not transitive |
| `<- noprelude.` in the main file disabled the prelude everywhere | it applies to its own file |
| defining `append/3` replaced the library's `append` everywhere | it replaces the name in your file only; `list.append` reaches the library's |
| clauses for a builtin warned (`shadowed-builtin`) and never ran | an error, `builtin-redefined`: rename the predicate |

### Changed

- **The command line** is `run`, `query`, `check`, `trace`, `repl` and `help`,
  with one option parser: options may follow the file (except for `run`), and
  an unknown option or command is an error with status 2. `query` takes
  `--json` and `--limit N`; every command takes `--memory SIZE` and
  `--max-depth N`. `--version` prints the version.
- **Exit statuses** are the same for every command: 0 success, 1 a negative
  result (no answer, only undefined answers, `main` failed, `check` found
  errors), 2 no result (wrong usage, an unreadable file, a load error, a fault,
  or a search stopped by the depth or memory limit), N for `halt N`. Running
  out of memory now exits 2 with one `Error:` line, where the runtime used to
  exit 251 and suggest `+RTS -M`.
- **The banner** appears only in `repl`.
- **`findall` copies each answer.** Variables still unbound in an answer are
  fresh, including the caller's own; `bagof`, `setof` and `aggregate_all`
  already did, and now all four agree.
- **A CLP(Z) constraint on something that can never be an integer** (an atom,
  a float, a string, a compound that is not arithmetic) is a sort error, as
  binding a constrained variable to one already was.
- **NaN is an arithmetic error.** Infinities stay numbers.
- **One way to do IO.** Queries are pure; output and file reads are effects
  of `io` predicates, started by `infera run` or `:do` in the REPL. `text G
  S` gives a grammar's text as a string, and `note T` writes to stderr for
  debugging. The 20 examples that printed from queries have a `main`, which
  prints what the queries printed.
- **`partial`** acknowledges recursion that is not proved total, which `unsafe`
  used to cover. `unsafe` keeps cut, dynamic facts and output. Unnecessary
  markers are reported as `unnecessary-unsafe` and `unnecessary-partial`.
- **Every file is a namespace.** `<- import "std/dcg".` and
  `<- import "./lib/shapes".` make `dcg.number` and `shapes.area` callable;
  `as NAME` renames, and two imports with one name are an error. Everything a
  file defines is public, and imports are not transitive.
- **Aliases**: `number <- alias dcg.number.` lets one file write `number`. It
  is resolved when the file loads and covers every arity.
- **The standard library stands on its own.** A bare name means the file's own
  predicate, then an alias, then the prelude, then a builtin, wherever it is
  written (also as data, as in `maplist double Xs`). A library therefore always
  calls its own definitions, and its helpers never meet a program's names.
- **Defining a builtin is an error** (`builtin-redefined`), where it was a
  warning and the clauses never ran.
- **Unknown directives are errors** again, as in 2.x before the standard
  library was embedded.

- **The repository is `hyperswine/infera`**, was `hyperswine/NeoProlog`. GitHub
  redirects links, clones and downloads. The documentation site does not
  redirect: it is now at <https://hyperswine.github.io/infera/>.
- **Licence: MIT**, was GPL-3.0-only.
- **Source files end in `.infera`.** `infera check` reports `old-extension` once
  for each `.nprolog` file, and commands that run a file warn on stderr.

### Fixed

- `label` and `minimize` run the attribute hooks of each value before
  choosing the next variable, on both engines. They ran them only once at the
  end, so `coroutine.freeze X (X > 1), X in 1..3, label [X]` gave `X = 1`.
- `std/clpq` prints its residuals as `lin` goals again; since attribute goals
  became grammars they printed the solver's internal state.
- `X > -1` and `X < -1` parse; a space before a negative number made `<` and
  `>` a syntax error.
- A CLP(Z) domain with neighbouring holes printed empty ranges such as
  `12..11`.
- `get_attr V clpz D` gives `D = inf .. sup` for a variable that CLP(Z)
  constraints mention but no domain narrows; it failed.
- With attributed variables in the program, which importing `std/coroutine` is
  enough for:
  - `call true` and `call fail` work; they reported an unknown predicate.
  - `!` as data stays `!`; it became an internal term such as `$cut -1`.
  - A goal held in a variable keeps its own cuts and conditions, as it already
    did in other programs.

### Added

- `check --json` reports `tabled` for each predicate. The tabling rule is
  written down in the README and frozen for 3.x.

- Attributed variables run on the fast Core engine, and CLP(Z) is an
  attribute module: `get_attr V clpz D` reads a domain, and a library may
  define `domain_hook` to hear when CLP(Z) narrows one of its variables.
- `std/clpz`: the global constraints `sum`, `element` and `cumulative`, on
  the same table of native propagators as the builtin `all_different`.
- `std/bdd`: reduced ordered binary decision diagrams as plain values,
  with model counts and weights.
- `std/clpb`: Boolean constraints (`sat`, `taut`, `sat_count`, `bool_label`).
- `std/clpq`: exact linear constraints over the rationals (`lin`,
  `lin_entailed`, `lin_min`, `lin_max`, `rat_float`), with answers projected
  onto the query's variables. A variable with a CLP(Z) domain brings its
  bounds into `lin`, and they follow as CLP(Z) narrows it.
- `std/delimited`: `reset`, `shift`, `resume` and `run` for pure code.
- Examples `mortgage`, `blending` and `circuit_equiv`; `job_shop`,
  `timetable` and `probabilistic` use the new libraries.

- `scripts/convert-to-3.py` converts 2.x programs: extensions, imports and
  qualified names, aliases for imported standard names, removed names, and
  `unsafe` split into `partial` and `unsafe` as `infera check` reports them.

### Removed

- The public Haskell library. Its modules are now the private sublibrary
  `infera:internal`, which only this package's executable, tests and
  benchmarks use.

- `write`, `print`, `writeln`, `nl` as a goal, `emit`, `read_file` and
  `phrase_from_file` outside `io`: each is an error naming its replacement.
- `false`, `all_distinct`, `labeling`, `memberchk` and `dif`, which repeated
  `fail`, `all_different`, `label`, `once (member ..)` and `!=`. Each is an
  error naming its replacement (`removed-name` in `check`), and the names are
  free for a program to define.
- `infera reg`, `neoprolog.conf`, `infera.conf` and module IDs (`"name#hash"`).
  Both forms are reported with the new spelling.
- The older of the two fast engines, which only tracing still used. Traces now
  come from the reference engine. No program changes meaning.

- The Homebrew formula in this repository. The maintained one is in
  [hyperswine/homebrew-tap](https://github.com/hyperswine/homebrew-tap).
