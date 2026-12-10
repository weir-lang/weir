// corpus.md §5.S.7 R-mut-copy-option-excl-state ❌ R-Loan: an exclusive instance on `Some(r)`, then `*r = 5` while `p` lives (hunt i05) (decision 7940)
// The `Option` literal's payload is the reborrow `&mut *r`.
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HO(mut o: Option<&mut Int>, d: &Int) for Pk2 { tail peek() { match self.o { Some(m) => &*m, None => self.d } } }
fn g(r: &mut Int, d: &Int) -> Int { with a = HO(Some<&mut Int>(r), d) { let p = a.peek(); *r = 5; *p } }
fn main() -> Int { let n = 1; let z = 0; g(&mut n, &z) }
