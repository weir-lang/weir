# Core concepts in one screen

The model behind every Weir program, in the words the surface language uses. Each line is expanded, with a program, in docs/reference.md (§ numbers below) and taught in docs/tutorial.md.

- **Effect**: a named set of operations (`effect Console { fn print(m: Str); }`). Allocation, errors, panics, I/O, time, tasks and threads are all effects (§6).
- **Handler**: an item that implements an effect's operations. `with H(args) { body }` installs it for `body`; `with c = H { … }` also names the *capability*, the handler instance the operations go to. An operation binds to the innermost handler of its effect in the code as written.
- **Row**: the `with …` list after a function's result type (`fn f() -> Int with Alloc, Throw<E>`). It lists every effect the body may perform, and each entry is a capability the caller passes for you. Rows are written, never inferred (§5.4).
- **Control kinds**: each operation declares what its handler may do with the code that performed it (§6.2). A handler may implement an operation at a stricter kind (`fallible` as `tail`, `once` as `linear`), and callers are checked against the kind of the handler in scope.

  | kind | the handler's clause | the performing code |
  |---|---|---|
  | `tail` | returns a result | an ordinary call |
  | `fallible` | returns, or `abort(v)` ends the `with` block | may be aborted |
  | `raise` | never returns; its value is the `with` block's | is aborted |
  | `terminal` | never returns; ends the process, no cleanup | stops |
  | `linear` | takes the continuation `cont k`; resumes it exactly once | may be suspended |
  | `once` | takes `cont k`; `resume k(v)` or `cancel k` | may be suspended or aborted |

- **Destruction kinds**: what may happen to a value no longer used (§5.2). By default a struct is destroyed for you where its scope ends (its `drop` block runs); `: copy` values are copied; `: forget` values need no destruction at all; `: linear` values must be consumed explicitly, on every path.
- **Edges and `on_abort`**: a point where code may be aborted (`fallible`, `raise`, `once`) is an *abort edge*. Values with destructors are destroyed there automatically; a `linear` value live across one must be guarded, `e on_abort { … }`, or the program is rejected (R-Edge, §3.12). A suspension (`linear`, `once`) is an edge where a task may move to another thread, so what it holds must be allowed to.
- **Regions**: every allocation is in a region, and `Alloc` capabilities serve one region each. `Box<T>` is a box in the caller's region, `Box<T> in r` in region `r`; `arena()` makes a region that frees everything at once, `with a { … }` allocates in it, and `fn f<r>() … with Alloc in r` takes a region parameter. Nothing may outlive its region (R-Escape, §7).
- **Limits and `realtime`**: `limit name = names … ground { … };` names what code may do: the effects it may name and the ground atoms (`heap`, `block`, `io`, `halt`, `thread`, `diverge`, `foreign`) it may perform; in a row it limits the function and every handler it is given. `realtime` excludes the heap, blocking and I/O (§6.7).
- **No ambient authority**: nothing is reachable without a capability. `main`'s row names what the program takes from the root (`Alloc`, `Panic`, `Stdout`, `Stdin`, `Env`, `Threads`, `Sys`, …, and each C library the program calls as a *foreign effect*, whose linked handler only the root installs and whose model the interpreter runs in its place), and everything else is a handler built over those (§9.4).
- **The four run results**, never confused with one another: an *outcome* (`value`, `unwind`, `halt` or `exit`, with the event trace); a *violation* (a run-time monitor caught what the checker should have rejected: on a checked program a Weir bug, or a bug in the program's own `unsafe` code); *inconclusive* (the interpreter ran out of fuel, depth or memory, every thread is blocked, or `main` names a foreign effect with no model to run in C's place); and *ill-formed* (only under `weir run --unchecked`: the run reached code the checker would have refused).

Contributors: the same concepts in the checker's explicit core language (capability parameters, `destroy`, edge sets A and S, `Box[r] T`) are in docs/core.md §1–§3, with its syntax in docs/syntax.md.
