// corpus.md §5.S.6 R-rc-holder-box-replaced ❌ R-Loan: `&**b` with `b: Box[heap] Rc` lends the box's payload `*b`, which `replace(&mut *b, …)` ends (decision 7820)
// The walk from the borrowed place passes the `Rc` and then the `Box` holding it: the loan is of `b` at path `[*]`. Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @10
//~ UNCHECKED violation object-liveness
fn main[al: Alloc]() -> Int {
    let b = new[al] (rc[al](1));
    let s = &**b;
    let o = replace(&mut *b, rc[al](7));
    destroy[al] o;
    let v = *s;
    destroy[al] b;
    v
}
