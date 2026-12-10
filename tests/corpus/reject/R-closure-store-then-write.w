// corpus.md §5.W.13 R-closure-store-then-write ❌ R-Loan: a closure stores a borrow of `b.x` into a capture, then replaces `b`
// The store's loan is ended in the body by the write after it, so what the capture holds where the body exits is that loan's dead generation: the summary carries it ended to the call (decision 717). Object-liveness monitor.
//~ ERROR R-Loan @15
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
    f();
    let v = *r;
    destroy b;
    v
}
