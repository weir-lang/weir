// corpus.md §5.S.7 A-mut-copy-perform-operand-reserved ✅ value 1: a copy of `r` handed to a perform stays reserved while a later operand reads `*s` through a shared reborrow of `r` (decisions 7940, 7962)
// A perform's place operand is two-phase as a call's is (R-Loan clause 16): `a.put(r, *s)` reads `*s` before the reborrow `&mut *r` begins.
//~ OUTCOME value 1
effect Pt { tail op put(x: &mut Int, y: Int) -> Int; }
handler HP for Pt { tail put(x: &mut Int, y: Int) { *x = y; y } }
fn g(r: &mut Int) -> Int {
    with a = HP() {
        let s = &*r;
        a.put(r, *s)
    }
}
fn main() -> Int { let n = 1; g(&mut n) }
