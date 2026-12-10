// corpus.md §5.L.4 R-guard-reinit-outer-borrow ❌ R-Loan

// An `on_abort` block is checked on a copy of the flow before its guarded expression, and the abort paths that run it replay what it consumes and stores; what it re-initialises was not replayed, so `r`, a borrow into the box `b` held before, survived the guard's `destroy b; b = new …` and read the freed box after the `Catch` (decision 306).
//~ ERROR R-Loan @14
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc, f: Free]() -> Int {
    let b = new[a] P { x: 1 };
    let r = &b.x;
    with c = Catch {
        c.throw("x") on_abort { destroy b; b = new[a] P { x: 2 }; };
    };
    let v = *r;
    destroy b;
    v
}
