// corpus.md §5.F A-bound-unpinned-migrating-cap ✅ `unpinned` is narrower than `any`: a capability whose own op migrates (`r.step`) and whose `run` runs a migrating callback is inferred `r: unpinned`, which the `strict` `Hop` meets

// The pin of `r.run` (its clause may hold what cannot move while it runs `g`) is the state fact of R-Migrate clause 9; with `io: migrates` kept, inference narrows `r` to `unpinned` (decision 636). Narrowed to `any`, as before, `Hop`'s migrating `step` would not satisfy the bound.
//~ OUTCOME value ()
//~ TRACE ran
effect Run { once op step() -> Unit; tail op run(g: fn() -> Unit) -> Unit; }
handler Hop for Run shared strict {
    once step() cont k { migrate(); resume k(()) }
    tail run(g: fn() -> Unit) { g() }
}
fn helper[r: Run migrates, io: Io migrates]() -> Unit {
    r.step();
    r.run(|| -> Unit { io.readable(); event("ran") });
}
fn main() -> Unit {
    with io = WorkStealing { with r = Hop { helper[r, io]() } }
}
