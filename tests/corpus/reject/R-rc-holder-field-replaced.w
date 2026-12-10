// corpus.md §5.S.6 R-rc-holder-field-replaced ❌ R-Loan: `&*x.h` lends the struct field `x.h` holding the `Rc`, which `replace(&mut x.h, …)` ends (decision 7820)
// The holder is a field on an exclusive path: the loan is of `x` at path `h`, so a write of `x.g` beside it ends nothing (A-rc-holder-other-field-replaced). Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @11
//~ UNCHECKED violation object-liveness
struct S: destruct { h: Rc[heap] Int }
fn main[al: Alloc]() -> Int {
    let x = S { h: rc[al](1) };
    let s = &*x.h;
    let o = replace(&mut x.h, rc[al](7));
    destroy[al] o;
    let v = *s;
    destroy[al] x;
    v
}
