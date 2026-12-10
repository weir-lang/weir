# API reference: `geo`

- [`geo::checks`](geo.checks.md): The package's tests: no `pub` item, so no committed `.iface`.
- [`geo::shapes`](geo.shapes.md): Shapes on a grid and their areas.
- [`geo::units::len`](geo.units.len.md): Lengths in whole units, for [`shapes`](geo.shapes.md).

## Reading the reference

Each entry shows a declaration as `weir fmt` writes it, then its doc comment. An effect's op has a
control kind, which says what a handler's clause may do with the code that performed it:

- `tail` (an op written without a kind): the clause's result is the op's; the performer is never aborted or suspended.
- `fallible`: the clause resumes at once or aborts the `with` (`abort(v)`).
- `raise`: the clause never resumes; the perform unwinds to the handler's `with`.
- `terminal`: the clause halts the process; nothing is cleaned up.
- `linear`: the clause takes the continuation (`cont k`) and resumes it exactly once: a suspension.
- `once`: the clause takes the continuation and resumes or cancels it: a suspension and an abort edge.

A function of a package lists its committed interface: the lines of its entry in the module's
`.iface`, which every caller outside the module is checked against (and its body must stay
within). `bound C: …` lines give each capability parameter's bound (what the function may do
through it); fact lines say what a call may do beyond its signature, among them `aborts:` (the
ops it may abort at), `may diverge`, `scheduling point:` (where it may suspend), `writes
through`, `writes regions`, `stores`, `destroys values of` and `loan of`; `callback` lines give
each callback parameter's envelope (the capabilities it may use) and what the function does
with it.
