// corpus.md §5.K.34 A-closure-repoint-other-field ✅ W-ClosureBorrow clause 7: a write through a capture re-pointed to `b.p` leaves a shared borrow of `b.q` alone
// The capture may have been given only the places the item borrows `&mut`, here `b.p`.
//~ OUTCOME value 3
struct B: forget { p: Int, q: Int }
fn ap(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let a = 1; let b = B { p: 2, q: 3 };
    let r = &mut a;
    let f = || -> Int { let s = &b.q; *r = 5; *s };
    r = &mut b.p;
    ap(f)
}
