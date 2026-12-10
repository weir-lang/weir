// corpus.md §5.L.4 A-guard-replace-use-other ✅ R-guard-replace-then-use's neighbour
// The guarded expression makes `r` borrow `b2`, which the guard does not replace: the loan it ends is of `b` (decision 703).
//~ OUTCOME value 0
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc, f: Free]() -> Int {
    let b = new[a] P { x: 1 };
    let b2 = new[a] P { x: 3 };
    let s = 0;
    let r = &s;
    with c = Catch {
        { r = &b2.x; c.throw("x") } on_abort { let m = replace(&mut b, new[a] P { x: 2 }); destroy m; let v = *r; () };
    };
    let w = *r;
    destroy b;
    destroy b2;
    0
}
