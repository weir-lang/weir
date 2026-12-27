// corpus.md §5.K.207 R-escape-clause-param-set-to-local ❌ R-Escape: a clause's `&mut` parameter is set to borrow a local of the clause, which ends first
// A clause's parameters are released after its body's own locals. (decision 16726).
//~ ERROR R-Escape @5
effect E { tail op o(x: &mut Int) -> Int; }
handler H for E { tail o(x: &mut Int) { let y = 7; x = &mut y; 1 } }
fn main() -> Int { let n = 1; with h = H { h.o(&mut n) } }
