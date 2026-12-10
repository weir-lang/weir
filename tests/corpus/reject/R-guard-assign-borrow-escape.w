// corpus.md §5.O.2 R-guard-assign-borrow-escape ❌ R-Escape

// An `on_abort` guard stores a borrow of the body's `x` into the outer `o`; the abort that runs the guard unwinds `x`, so `o` would dangle. The guard's stores hold on the abort paths that run it, as a store before the abort does (R-abort-path-copy-local; decision 259). Borrow-liveness monitor.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
fn main() -> Int {
    let y = 0;
    let o = &y;
    let v = with t = Catch { let x = 5; risky[t](1) on_abort { o = &x } };
    *o +% v
}
