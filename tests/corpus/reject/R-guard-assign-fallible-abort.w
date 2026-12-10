// corpus.md §5.O.2 R-guard-assign-fallible-abort ❌ R-Escape

// The guard of a perform whose `fallible` clause aborts stores a borrow of the body's `x` into the outer `o` (decision 259). Borrow-liveness monitor.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
effect Ask { fallible op ask() -> Int; }
handler H for Ask { fallible ask() { abort(0) } }
fn main() -> Int {
    let y = 0;
    let o = &y;
    let v = with a = H { let x = 5; a.ask() on_abort { o = &x } };
    *o +% v
}
