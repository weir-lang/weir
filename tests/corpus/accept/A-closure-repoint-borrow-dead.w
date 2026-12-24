// corpus.md §5.K.34 A-closure-repoint-borrow-dead ✅ W-ClosureBorrow clause 7: a shared borrow of `b` used before a write through a capture re-pointed to `b`, and not after
// The body's borrow ends no loan the capture may not hold, so `*r` is still used.
//~ OUTCOME value 2
fn ap(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let a = 1; let b = 2;
    let r = &mut a;
    let f = || -> Int { let s = &b; let v = *s; *r = 5; v };
    r = &mut b;
    ap(f)
}
