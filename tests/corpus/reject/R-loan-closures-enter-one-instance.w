// corpus.md §5.S.2 R-loan-closures-enter-one-instance ❌ R-Loan: two closures handed on together, of which one enters an instance that writes through an `&mut` and the other enters the same one, or reads what that writes
//~ ERROR R-Loan @8
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
effect Z { tail op set() -> Int; }
handler H(mut q: &mut Int) for Z { tail set() { *self.q = *self.q +% 1; *self.q } }
fn both(f: fn() -> Int, g: fn() -> Int) -> Int { f() +% g() }
fn twice() -> Int { let n = 0; with z = H(&mut n) { both(|| -> Int { z.set() }, || -> Int { z.set() }) } }
fn read() -> Int { let n = 0; with z = H(&mut n) { both(|| -> Int { z.set() }, || -> Int { n }) } }
fn main() -> Int { twice() +% read() }
