// corpus.md §5.S.7 A-mut-copy-with-operand-reserved ✅ value 1: a copy of `r` handed to a `with` instance stays reserved while a later field reads `*s` through a shared reborrow of `r` (decisions 7940, 7962)
// A `with`'s place operand is two-phase as a perform's is (R-Loan clause 16): `HS(r, *s)` reads `*s` before the reborrow `&mut *r` begins.
//~ OUTCOME value 1
effect Pk2 { tail op peek() -> Int; }
handler HS(mut h: &mut Int, k: Int) for Pk2 { tail peek() { *self.h } }
fn g(r: &mut Int) -> Int {
    let s = &*r;
    with a = HS(r, *s) { a.peek() }
}
fn main() -> Int { let n = 1; g(&mut n) }
