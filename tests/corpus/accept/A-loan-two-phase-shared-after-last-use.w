// corpus.md §5.S.2 A-loan-two-phase-shared-after-last-use ✅ R-loan-two-phase-ends-at-call-generic with `&x16` after the last use of `x18`: the shared borrow ends the `&mut x16` operand's loan, which nothing uses after it
// The neighbour of R-loan-two-phase-ends-at-call-generic (decision 7386): `*x18` reads before `&x16` is taken. Value 12.
//~ OUTCOME value 12
fn g1<U0: drops {}, U1: copy>(a0: &mut U0, a1: &mut U1, a2: Int) -> Int { 6 }
fn main() -> Int {
    let x16 = 8;
    let x17 = 4;
    let x18 = &mut x17;
    let x19 = g1<&mut Int, Int>(&mut x18, &mut x16, 3);
    let c = *x18;
    let x28 = &x16;
    c +% *x28
}
