// corpus.md §5.L.4 A-guard-write-other-field ✅ R-guard-replace-then-use's neighbour
// The guarded expression makes `r` borrow `b.y`; the guard writes `b.x`, a place that does not overlap it, and reads `*r` after (decision 703).
//~ OUTCOME value 0
struct Q: forget { x: Int, y: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc, f: Free]() -> Int {
    let b = new[a] Q { x: 1, y: 2 };
    let s = 0;
    let r = &s;
    with c = Catch {
        { r = &b.y; c.throw("x") } on_abort { b.x = 5; let m = &mut b.x; *m = 6; let v = *r; () };
    };
    let w = *r;
    destroy b;
    0
}
