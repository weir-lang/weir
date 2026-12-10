// corpus.md §5.O.2 R-guard-store-forgotten-copy ❌ R-Escape

// As R-guard-assign-fallible-abort with `forget x;` before the guarded perform: the forgotten copy local stays live (decision 124), so the guard's store of `&x` into the outer `o` holds on the abort path (decision 276). Borrow-liveness monitor.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
effect Ask { fallible op ask() -> Int; }
handler H for Ask { fallible ask() { abort(0) } }
fn main() -> Int {
    let y = 0;
    let o = &y;
    let v = with a = H { let x = 5; forget x; a.ask() on_abort { o = &x } };
    *o +% v
}
