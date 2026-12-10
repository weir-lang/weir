// corpus.md §5.S.6 R-rc-holder-callee-replaced ❌ R-Loan: a callee handed `&mut c` while `s = &*c` lives may replace the handle, which ends the loan of `c` (decision 7820)
// The `&mut c` operand writes `c` at the call (R-Loan clause 15): `take` replaces it and the caller destroys the old copy. Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @11
//~ UNCHECKED violation object-liveness
fn take[al: Alloc[heap]](m: &mut Rc[heap] Int) -> Rc[heap] Int { replace(m, rc[al](7)) }
fn main[al: Alloc[heap]]() -> Int {
    let c = rc[al](1);
    let s = &*c;
    let o = take[al](&mut c);
    destroy[al] o;
    let v = *s;
    destroy[al] c;
    v
}
