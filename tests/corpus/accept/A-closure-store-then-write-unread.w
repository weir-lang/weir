// corpus.md §5.W.13 A-closure-store-then-write-unread ✅ R-Loan: R-closure-store-then-write with `r` not read after the call
// An ended loan is reported where it is used: nothing reads `r` after `f()` (decision 717).
//~ OUTCOME value 0
struct P: forget { x: Int }
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    let f = || -> Unit {
        let o = replace(&mut r, &b.x); forget o;
        let m = replace(&mut b, new[a] P { x: 2 }); destroy m;
    };
    f();
    destroy b;
    0
}
