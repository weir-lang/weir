// corpus.md §5.S.4 R-loan-holder-reborrow-call-result ❌ R-Loan: the `&mut` a holder gets back from a call borrowing its local (`pick(&mut m)` returning `*b`) lends `m` at a path the callee chose; a write through a holder of it lands under that place, past `m`'s `&mut`, so `fset(&mut t)` ends `w = &*t.m`'s loan (R-Loan clause 15; decision 14890)
// Accepted at e14b091f4 (frozen-referent): the result's own loan lends the slot `m`, which no `&mut Int` points into, and the write's frontier dropped what lies under it, so the write landed nowhere. Since 14890 an own loan's place the written type cannot point into is a place the value was read from, for a write as for a store (R-Store clause 9).
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct S: forget { m: &mut Int }
fn pick(b: &mut &mut Int) -> &mut Int { *b }
fn fset(t: &mut S) -> Unit { *(*t).m = 5 }
fn g(m: &mut Int) -> Int {
    let u = pick(&mut m);
    let t = S { m: u };
    let w = &*t.m;
    fset(&mut t);
    *w
}
fn main() -> Int {
    let n = 0;
    g(&mut n)
}
