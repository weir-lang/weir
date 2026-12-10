// corpus.md §5.S.6 R-rc-holder-box-payload-replaced ❌ R-Loan: `&**x` with `x: Rc[heap] Box[heap] Int` points into a `Box` the `Rc`'s payload owns and lends `x`, which `replace(&mut x, …)` ends (decision 7824)
// The walk passes the payload's `Box` after the handle: storage a box in the payload owns lives only while the cell does. Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @10
//~ UNCHECKED violation object-liveness
fn main[al: Alloc]() -> Int {
    let x = rc[al](new[al] (1));
    let s = &**x;
    let o = replace(&mut x, rc[al](new[al] (7)));
    destroy[al] o;
    let v = *s;
    destroy[al] x;
    v
}
