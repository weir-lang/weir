// corpus.md §5.S.2 A-state-lend-own-finally-self-path-result ✅ value 0: in `finally[c]`, `id(&self.y)` and `&self.y` live across `self.x = 5`, with a result of `c` read before it
// A result whose own loan is of a `self` path keeps that path (`id(&self.y)` refines `&self.y`, R-Loan clause 14): the write of another field meets neither. Only a result reaching the state through the own capability, which no `self` path lent, lends the state at a path no loan knows (decision 8050).
//~ OUTCOME value 0
fn id(r: &Int) -> &Int { r }
effect Rd { tail op peek() -> &Int; }
handler S(k: Int, mut x: Int, mut y: Int) for Rd {
    tail peek() { &self.k }
    finally[c] { let t = c.peek(); let a = *t; let p = id(&self.y); let q = &self.y; self.x = 5; let v = *p +% *q +% a; () }
}
fn main() -> Int { with h = S(1, 1, 2) { 0 } }
