// corpus.md §5.W.12 R-loan-excl-two-mut-args ❌ R-Loan: one entity passed for two `&mut` parameters
// Two `&mut` parameters are distinct storage to the callee (R-Loan, Handing), so arguments that alias meet at the call.
//~ ERROR R-Loan @8
struct E: forget { hp: Int, atk: Int }
fn attack(a: &mut E, b: &mut E) -> Unit { b.hp = b.hp -% a.atk; }
fn main() -> Int {
    let e = E { hp: 10, atk: 3 };
    attack(&mut e, &mut e);
    e.hp
}
