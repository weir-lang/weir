// corpus.md §5.K.68 A-kernel-referent-store-entry-sole ✅ value 0: `f` stores what `h.peek` returns into the only borrow field of its by-value parameter `p`, then enters `h`: the store lands in `p` alone, dead at the entry (decision 9390)
// The path `p.p` covers every part of `R` able to hold a borrow, so the store replaces what `p` holds and lands nowhere `p` reaches, not in the referent standing for the caller's storage (R-Store clause 1); `h.bump()` meets no live loan. Before decision 9390 the store was a weak update of `p` and what it reaches, so the loan was live after every later use and the call R-Bound (R-kernel-referent-store-entry keeps that program with a second borrow field).
//~ OUTCOME value 0
effect Rd { tail op peek(x: &Int) -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd {
    tail peek(x: &Int) { x } tail bump() { self.n = self.n +% 1 }
}
struct R: forget { p: &Int, n: Int }
fn f[h: Rd](p: R, y: &Int) -> Int {
    p.p = h.peek(y);
    h.bump();
    0
}
fn main() -> Int { let z = 1; with h = H(1) { f[h](R { p: &z, n: 0 }, &z) } }
