// corpus.md §5.W.13 A-closure-write-then-store ✅ R-Loan: R-closure-store-then-write with the write before the store
// The capture holds the live loan where the body exits, so the call takes it live and `*r` reads the new box (decision 717).
//~ OUTCOME value 2
struct P: forget { x: Int }
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    let f = || -> Unit {
        let m = replace(&mut b, new[a] P { x: 2 }); destroy m;
        let o = replace(&mut r, &b.x); forget o;
    };
    f();
    let v = *r;
    destroy b;
    v
}
