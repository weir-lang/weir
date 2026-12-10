// corpus.md §5.W.13 R-closure-store-then-write-nested ❌ R-Loan: R-closure-store-then-write called through a second closure
// `g`'s body stores the dead generation `f`'s summary hands its capture `r`, so `g`'s summary carries the loan ended too (decision 717). Object-liveness monitor.
//~ ERROR R-Loan @16
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    let f = || -> Unit {
        let o = replace(&mut r, &b.x); forget o;
        let m = replace(&mut b, new[a] P { x: 2 }); destroy m;
    };
    let g = || -> Unit { f(); };
    g();
    let v = *r;
    destroy b;
    v
}
