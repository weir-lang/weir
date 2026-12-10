// corpus.md §5.K.152 R-loan-hand-struct-field-borrow ❌ R-Loan: `&mut x.a` handed beside a struct holding `&x.b`: only two borrows' places are compared by path, a struct holding one is compared by the storage it reaches
// Handing leaves out the storage two handed *borrows*' places share where their paths are apart (decision 1310); `P` is no borrow, so `x` is compared whole. A precision loss, not a hole: unchecked, value 2. (kills `src/check/loans.rs` `replace || with && in Checker::handed_place`, under which `P`'s one loan's place, `x.b`, is apart from `x.a`)
//~ ERROR R-Loan @9
struct X: forget { a: Int, b: Int }
struct P: forget { r: &Int }
fn f(m: &mut Int, p: P) -> Int { *m = 1; *p.r }
fn main() -> Int {
    let x = X { a: 0, b: 2 };
    f(&mut x.a, P { r: &x.b })
}
