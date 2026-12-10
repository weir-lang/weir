// corpus.md §5.L.4 A-guard-reinit-use-other ✅ R-guard-reinit-then-use's neighbour
// The guarded expression makes `r` borrow `s`, which the guard does not touch (decision 319).
//~ OUTCOME value 0
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc, f: Free]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 3;
    let r = &s;
    with c = Catch {
        { r = &s; c.throw("x") } on_abort { destroy b; b = new[a] P { x: 2 }; event("v"); let v = *r; () };
    };
    destroy b;
    0
}
