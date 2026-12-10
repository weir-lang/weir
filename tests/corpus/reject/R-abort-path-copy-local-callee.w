// corpus.md §5.O.2 R-abort-path-copy-local-callee ❌ R-Escape

// As R-abort-path-copy-local, with the abort from `boom[c]()`, which throws to a `Catch` under `coin()`. Borrow-liveness monitor. As R-abort-path-copy-local, with the abort from a callee under `coin()` (R-Escape at the store).
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn boom[t: Throw]() -> Unit { if coin() { t.throw("e") } else { () } }
fn main() -> Int {
    let y = 1;
    let q = &y;
    with c = Catch { { let x = 5; q = &x; boom[c](); q = &y; () }; () };
    *q
}
