// corpus.md §5.K.22 A-clause-state-field-write-beside-shared ✅ A clause writes `self.b.n`, an owned field of its state, beside the shared `&P` field `a` it reads: only a path through `a` is read-only (decision 301; value 2)
//~ OUTCOME value 2
struct P: forget { n: Int }
effect Bump { tail op bump() -> Int; }
handler H(a: &P, mut b: P) for Bump { tail bump() { self.b.n = self.a.n +% 1; self.b.n } }
fn main() -> Int { let p = P { n: 1 }; with h = H(&p, P { n: 0 }) { h.bump() } }
