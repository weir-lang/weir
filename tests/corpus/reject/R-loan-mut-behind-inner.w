// corpus.md §5.L.4 R-loan-mut-behind-inner ❌ R-Loan clause 21: A-loan-mut-behind-inner's neighbour uses the borrow of `**t` after a write through the `&mut &mut` borrow lands there, or replaces the `&mut` it goes through and uses it
//~ ERROR R-Loan @6
//~ ERROR R-Loan @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
fn read(t: &mut &mut Int) -> Int { let u = &mut *t; let p = &**t; **u = 22; *p }
fn write(t: &mut &mut Int) -> Int { let u = &mut *t; let p = &mut **t; **u = 22; *p }
fn both(t: &mut &mut Int) -> Int { let u = &mut *t; *t = &mut **t; **u }
fn main() -> Int { let n = 0; let m = &mut n; read(&mut m) +% write(&mut m) +% both(&mut m) }
