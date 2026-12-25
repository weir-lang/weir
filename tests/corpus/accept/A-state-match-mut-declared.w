// corpus.md §5.S.2 A-state-match-mut-declared ✅ R-SharedState: `match &mut self.e` writes the field `H` declares `mut`, and `match &self.k` reads one it does not
// Control of R-state-match-mut-undeclared: `e` is declared `mut`, so its arms may write it, and a shared `match` is no plain write (R-SharedState clause 1, decision 16506).
//~ OUTCOME value 29
enum Opt: forget copy { Full(Int), Empty }
effect Rd { tail op bump() -> Int; }
handler H(mut e: Opt, k: Opt) for Rd {
    tail bump() {
        let n = match &self.k { Full(q) => *q, Empty => 0 };
        match &mut self.e { Full(p) => { *p = *p +% n; *p }, Empty => 0 }
    }
    finally { match &mut self.e { Full(p) => { *p = 0; () }, Empty => () } }
}
fn main() -> Int { with h = H(Full(1), Full(9)) { h.bump() +% h.bump() } }
