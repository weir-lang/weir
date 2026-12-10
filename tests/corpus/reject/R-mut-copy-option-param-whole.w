// corpus.md §5.S.7 R-mut-copy-option-param-whole ❌ R-Loan: a by-value `Option<&mut Int>` parameter handed whole to an instance and written through a binder of it (hunt k08) (decision 7940)
// An `Option` holding an `&mut` is a `copy` holder: its copy into the constructor reborrows what the payload points to.
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HO(mut o: Option<&mut Int>, d: &Int) for Pk2 { tail peek() { match self.o { Some(m) => &*m, None => self.d } } }
fn g(o: Option<&mut Int>, d: &Int) -> Int { with a = HO(o, d) { let p = a.peek(); match o { Some(m) => { *m = 5; () }, None => () }; *p } }
fn main() -> Int { let n = 1; let z = 0; g(Some<&mut Int>(&mut n), &z) }
