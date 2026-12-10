// corpus.md §5.S.6 R-rc-holder-arc-replaced ❌ R-Loan: R-rc-holder-local-replaced with an `Arc` (decision 7820)
// An `Arc` payload lives while some copy of the handle does, as an `Rc`'s: `&*c` lends `c`. Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @10
//~ UNCHECKED violation object-liveness
fn main[al: Alloc]() -> Int {
    let c = arc[al](1);
    let s = &*c;
    let o = replace(&mut c, arc[al](7));
    destroy[al] o;
    let v = *s;
    destroy[al] c;
    v
}
