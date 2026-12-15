// corpus.md §5.W.18 R-dyn-cap-param-loan ❌ R-HandOut, R-Dyn: a `dyn` body borrows one capability parameter's state and enters the other
// A call of a box reads only its type, so the body's loans on its capability parameters cannot be checked against what a call supplies: R-Dyn clause 4 at the literal (decision 735). Before, accepted, and `f[g, h]()` with `g = G[h]` fired the receiver-loan monitor.
//~ ERROR R-HandOut @7
//~ ERROR R-Dyn @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn main[al: Alloc]() -> Int {
    let f = dyn[al] fn[c: X any, e: Rd any] || -> Int { let p = e.peek(); c.x(); *p };
    let r = with h = H(1) { with g = G[h] { f[g, h]() } };
    destroy f;
    r
}
