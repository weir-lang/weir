// corpus.md §5.K.208 R-closure-borrow-a-closure-that-repoints-the-borrow-it-writes-by ❌ W-ClosureBorrow, R-Loan: the closure stores a borrow of `b`, which it captures, in `r` outside it, while `s` in it still reads `b`
// Found by breaking the self-hosted check: with a mutant of `reruns` (origin.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ClosureBorrow @17
//~ ERROR R-Loan @18
//~ UNCHECKED outcome
struct T: forget { x: Int }
struct S: forget { f: T }
fn get(w: &mut S) -> &mut T { &mut (*w).f }
fn ap(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let b = S { f: T { x: 2 } };
    let a = T { x: 1 };
    let r = &mut a;
    let f = || -> Int {
        let s = &b.f.x;
        (*r).x = 5;
        r = get(&mut b);
        *s
    };
    ap(f)
}
