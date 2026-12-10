// corpus.md §5.S.2 R-loan-two-phase-ends-at-call-storing ❌ R-Loan: `g1(&mut x18, &mut x16)` stores `a1` through `a0`, so `x18` holds the `&mut x16` operand's loan, two-phase only while the call takes its operands: `&x16` after the call ends it, and `*x18` uses an ended loan (R-Loan clauses 14, 16; decisions 7344, 7386)
// Refused by the footprint, not the run: the unchecked run reads `x16` through `x18` beside `&x16`, both reads, and ends value 16 (outcome). `KW.check` kept the operand's loan exempt from shared-borrow ends for the rest of the unit and accepted this until decision 7386.
//~ ERROR R-Loan @12
//~ UNCHECKED outcome
fn g1(a0: &mut &mut Int, a1: &mut Int) -> Int { *a0 = a1; 6 }
fn main() -> Int {
    let x16 = 8;
    let x17 = 4;
    let x18 = &mut x17;
    let x19 = g1(&mut x18, &mut x16);
    let x28 = &x16;
    let c = *x18;
    c +% *x28
}
