// corpus.md §5.S.2 R-state-reflect-match-mut-undeclared ❌ R-SharedState: `comptime match &mut self.s`, a variant loop's `match &mut self.s` and a closure's `match &mut self.e` write fields `H` does not declare `mut`
// R-state-match-mut-undeclared through the two reflected matches, whose view `p` writes the fields of a struct as of an enum's variant (W-FieldLoop clause 6), and inside a closure of a clause (R-SharedState clause 1, decision 16506). No monitor watches a declaration: the unchecked run ends in 16.
//~ ERROR R-SharedState @10
//~ ERROR R-SharedState @12
//~ ERROR R-SharedState @16
enum Opt: forget copy { Full(Int), Empty }
struct S: forget copy { a: Int, b: Int }
effect Rd { tail op whole() -> Int; tail op each() -> Int; tail op late() -> Int; }
handler H(s: S, e: Opt) for Rd {
    tail whole() { comptime match &mut self.s { [v](p) => { p.b = 9; p.b } } }
    tail each() {
        comptime for v in variants<S>() { match &mut self.s { [v](p) => { p.b = 7; () }, _ => () } };
        self.s.b
    }
    tail late() {
        let c = || -> Int { match &mut self.e { Full(p) => { *p = 0; *p }, Empty => 0 } };
        c()
    }
}
fn main() -> Int { with h = H(S { a: 1, b: 2 }, Full(1)) { h.whole() +% h.each() +% h.late() } }
