// corpus.md §5.O.1 R-onabort-resume-body-aborts ❌ R-OnAbort, R-Bound

// The resumed body's edges to outer handlers are the `resume` expression's, in a clause as in `finally`, so an `on_abort` block in a clause that resumes a body that aborts has an A edge (§8.6). That A edge has two causes, the resume envelope's A and `t.throw` through the re-entered clause; inference narrows both (decision 126), so `Catch` supplied for `t` is R-Bound at the `with`. The block's `()`-typed value against the answer `R` stays R-OnAbort. Cleanup-escape monitor. An `on_abort` block in a clause resumes a body that aborts to `t`: the resume's A edge is the block's; inference narrows both its causes, the resume envelope and `t.throw`, so `Catch` is R-Bound at the `with` (and the block's `()` against `R` is R-OnAbort).
//~ ERROR R-OnAbort @10
//~ ERROR R-Bound @14
//~ UNCHECKED violation cleanup-escape
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Park { once op park() -> Unit; }
handler P[t: Throw, al: Alloc] for Park {
    once park() cont k { t.throw("clause") on_abort { resume k(()) }; resume k(()) }
}
fn go[t: Throw](n: Int) -> Unit { if n == 1 { t.throw("body") } else { () } }
fn main[al: Alloc]() -> Unit {
    with t = Catch { with p = P[t, al] { p.park(); event("resumed"); go[t](1); () } }
}
//| handler Catch for Throw { raise throw(m: Str) { event("caught") } }
//| effect Park { once op park() -> Unit; }
//| handler P[t: Throw] for Park {
//|     once park() cont k { t.throw("clause") on_abort { resume k(()) }; resume k(()) }
//| }
//| fn go[t: Throw](n: Int) -> Unit { if n == 1 { t.throw("body") } else { () } }
//| fn main() -> Unit {
//|     with t = Catch { with p = P[t] { p.park(); event("resumed"); go[t](1); () } }
//| }
