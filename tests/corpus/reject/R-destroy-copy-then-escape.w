// corpus.md §5.O.2 R-destroy-copy-then-escape ❌ R-Escape

// `destroy` of a copy value takes a copy too (decision 124): the local, and what it borrows, stays live, so a guard's store of a borrow of it into the outer `o` holds on the abort path (decision 276). Borrow-liveness monitor.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
effect Ask { fallible op ask() -> Int; }
handler H for Ask { fallible ask() { abort(0) } }
fn main() -> Int {
    let y = 0;
    let o = &y;
    let v = with a = H { let x = 5; let r = &x; destroy r; a.ask() on_abort { o = r } };
    *o +% v
}
