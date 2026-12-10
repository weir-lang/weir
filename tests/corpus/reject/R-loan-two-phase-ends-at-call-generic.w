// corpus.md §5.S.2 R-loan-two-phase-ends-at-call-generic ❌ R-Loan: `g1(&mut x18, &mut x16, 3)` with a generic callee that may store `a1` through `a0`: once the call has taken its operands `&mut x16` is two-phase no longer, so `&x16` after it ends that loan, which `x18` may now hold (R-Loan clauses 14, 16; decisions 7344, 7386)
// Refused by signature: the callee's body stores nothing, so the unchecked run reads `x17` through `x18` and ends value 12 (outcome). `KW.check` kept a call's footed `&mut` operand loans exempt from shared-borrow ends for the rest of the unit (`Ctx.twoPhase` only grew) and accepted this until decision 7386 dropped them once the call takes its operands. A-loan-two-phase-shared-after-last-use is the neighbour: `&x16` after the last use of `x18`.
//~ ERROR R-Loan @12
//~ UNCHECKED outcome
fn g1<U0: drops {}, U1: copy>(a0: &mut U0, a1: &mut U1, a2: Int) -> Int { 6 }
fn main() -> Int {
    let x16 = 8;
    let x17 = 4;
    let x18 = &mut x17;
    let x19 = g1<&mut Int, Int>(&mut x18, &mut x16, 3);
    let x28 = &x16;
    let c = *x18;
    c +% *x28
}
