// corpus.md §5.S.7 A-mut-copy-operand-two-phase ✅ value 1: a copy of `r` handed to a call stays reserved while a later operand reads `*s` through a shared reborrow of `r` (hunt m11, decisions 7940, 7941)
// A call's place operand is two-phase as `&mut r` is (R-Loan clause 16): `two(r, *s)` reads `*s` before the reborrow `&mut *r` begins.
//~ OUTCOME value 1
fn two(a: &mut Int, b: Int) -> Int { *a = b; *a }
fn main() -> Int {
    let n = 1;
    let r = &mut n;
    let s = &*r;
    two(r, *s)
}
