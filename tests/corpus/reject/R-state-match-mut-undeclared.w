// corpus.md §5.S.2 R-state-match-mut-undeclared ❌ R-SharedState: `match &mut self.e` in a clause and in `finally` writes a field `H` does not declare `mut`
// A `match &mut p` borrows `p` `&mut` as `&mut p` does (R-SharedState clause 1, decision 16506): each is reported at its `p`. No monitor watches a declaration, so the unchecked run ends in 29: the arm's write lands. Neighbour: A-state-match-mut-declared.
//~ ERROR R-SharedState @8
//~ ERROR R-SharedState @9
enum Opt: forget copy { Full(Int), Empty }
effect Rd { tail op bump() -> Int; }
handler H(e: Opt) for Rd {
    tail bump() { match &mut self.e { Full(p) => { *p = *p +% 9; *p }, Empty => 0 } }
    finally { match &mut self.e { Full(p) => { *p = 0; () }, Empty => () } }
}
fn main() -> Int { with h = H(Full(1)) { h.bump() +% h.bump() } }
