// corpus.md §5.K.208 R-loan-a-callee-keeps-what-is-behind-two-muts ❌ R-Loan: `touch` stores a reborrow of `**x` in `*q`'s field, so `h` holds what `**t` is when it is written
// Found by breaking the self-hosted check: with a mutant of `Lending::takes` (excl.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Loan @16
//~ UNCHECKED outcome
struct S: forget { f: &mut &Int, n: Int }
fn touch(q: &mut S, x: &mut &mut Int) -> Unit { *(*q).f = &**x; }
fn main() -> Int {
    let z = 7;
    let u = 4;
    let t0 = &mut u;
    let t = &mut t0;
    let i = &z;
    let h = S { f: &mut i, n: 1 };
    touch(&mut h, &mut *t);
    let e = &h.f;
    **t = 5;
    0
}
