// corpus.md §5.W.13 R-closure-store-then-write-branch ❌ R-Loan: R-closure-store-then-write with the write on one branch
// The capture holds the live loan on one path out of the body and its dead generation on the other: the call takes both (decision 717). Object-liveness monitor.
//~ ERROR R-Loan @15
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    let f = |c: Bool| -> Unit {
        let o = replace(&mut r, &b.x); forget o;
        if c { let m = replace(&mut b, new[a] P { x: 2 }); destroy m; } else { () }
    };
    f(coin());
    let v = *r;
    destroy b;
    v
}
