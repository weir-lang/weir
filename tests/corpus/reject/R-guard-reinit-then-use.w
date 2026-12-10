// corpus.md §5.L.4 R-guard-reinit-then-use ❌ R-Loan
// The guarded expression makes the outer `r` borrow the box `b`; the guard destroys and re-initialises `b`, then reads `*r`: the guard is checked where the abort runs it, so its write to `b` ends the loan `r` holds (decisions 319, 718).
//~ ERROR R-Loan @12
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc, f: Free]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    with c = Catch {
        { r = &b.x; c.throw("x") } on_abort { destroy b; b = new[a] P { x: 2 }; event("v"); let v = *r; () };
    };
    destroy b;
    0
}
