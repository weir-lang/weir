// corpus.md §5.S.2 R-loan-capability-handed-twice ❌ R-Loan: one capability is supplied for two parameters, or beside one whose clauses enter it, and its instance writes through an `&mut` that both then reach
//~ ERROR R-Loan @9
//~ ERROR R-Loan @10
//~ UNCHECKED outcome
effect Z { tail op set() -> Int; }
handler H(mut q: &mut Int) for Z { tail set() { *self.q = *self.q +% 1; *self.q } }
handler Via[z: Z](mut k: Int) for Z { tail set() { self.k = z.set(); self.k } }
fn both[a: Z, b: Z]() -> Int { a.set() +% b.set() }
fn itself() -> Int { let n = 0; with z = H(&mut n) { both[z, z]() } }
fn given() -> Int { let n = 0; with z = H(&mut n) { with y = Via[z](1) { both[z, y]() } } }
fn main() -> Int { itself() +% given() }
