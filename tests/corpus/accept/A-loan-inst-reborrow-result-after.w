// corpus.md §5.S.2 A-loan-inst-reborrow-result-after ✅ value 9: R-loan-inst-reborrow-result's neighbour, the result borrowed after the `with`'s exit
// `p` is reborrowed as there, but `&*p` is taken once the `finally` that writes `*p` has run (decision 6580).
//~ OUTCOME value 9
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { () } finally { *self.m = 9 } }
fn f(p: &mut Int) -> &Int {
    p = &mut *p;
    with h = B(&mut *p) { h.bump() };
    &*p
}
fn main() -> Int { let n = 0; let w = f(&mut n); *w }
