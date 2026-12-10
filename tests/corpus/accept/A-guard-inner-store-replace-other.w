// corpus.md §5.L.4 A-guard-inner-store-replace-other ✅ R-guard-inner-store-replace-use-after's neighbour
// The inner guard stores a borrow of `b2.x`, which the outer guard's `replace` of `b` leaves alone (decision 709).
//~ OUTCOME value 3
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc, f: Free]() -> Int {
    let b = new[a] P { x: 1 };
    let b2 = new[a] P { x: 3 };
    let s = 0;
    let r = &s;
    with c = Catch {
        c.throw("x") on_abort { r = &b2.x; } on_abort { let m = replace(&mut b, new[a] P { x: 2 }); destroy m; () };
    };
    let v = *r;
    destroy b;
    destroy b2;
    v
}
