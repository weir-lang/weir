// corpus.md §5.S.2 R-loan-two-phase-nested-call ❌ R-Loan: `f(&mut a, g(&mut h, &mut b), k(&a))`: the inner call `g` takes its operands, so `&mut b`, which `g` stores in `h`, is two-phase no longer and `&b` after the call ends it; the outer call's `&mut a` stays two-phase while `f` checks its operands, so `k(&a)` ends nothing (R-Loan clauses 14, 16; decisions 7344, 7386)
// Only `*h` is reported. `KW.check` kept every footed operand loan two-phase for the rest of the unit and accepted this until decision 7386, which drops a call's own operands' loans when it has taken them and leaves an outer call's in progress. Unchecked, both reads see `b`'s value: outcome.
//~ ERROR R-Loan @15
//~ UNCHECKED outcome
fn g(p0: &mut &mut Int, b0: &mut Int) -> Int { *p0 = b0; 3 }
fn k(c0: &Int) -> Int { *c0 }
fn f(a0: &mut Int, n: Int, m: Int) -> Int { *a0 = n; m }
fn main() -> Int {
    let a = 8;
    let b = 4;
    let z = 1;
    let h = &mut z;
    let r = f(&mut a, g(&mut h, &mut b), k(&a));
    let s = &b;
    let c = *h;
    c +% *s +% a +% r
}
