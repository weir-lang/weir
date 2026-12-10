// corpus.md §5.S.2 A-loan-inst-finally-result-after ✅ value 9: R-loan-inst-finally-result's neighbour, the result borrowed after the `with`'s exit
// `&*p` is taken once the `finally` that writes `*p` has run, so no write ends its loan before the caller reads it (decision 6580).
//~ OUTCOME value 9
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { () } finally { *self.m = 9 } }
fn f(p: &mut Int) -> &Int {
    with h = B(&mut *p) { h.bump() };
    &*p
}
fn main() -> Int { let n = 0; let w = f(&mut n); *w }
