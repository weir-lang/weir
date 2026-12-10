// corpus.md §5.K.68 A-kernel-referent-store-entry ✅ value 0: `f` stores what `h.peek` returns into a field of its by-value parameter `p` beside a second borrow field, then enters `h`: the store lands in `p` alone, dead at the entry (decision 12625)
// `p.p = h.peek(y)` is a weak update of `p` (`store_origins`), the path leaving a borrow field beside it (`q`; decision 9390, A-kernel-referent-store-entry-sole for the one-field form), and past `p` it lands only where a write through `p` would (`store_reach`, R-Store clause 1): `p`'s fields are shared borrows, so the referent standing for the caller's storage gains nothing, and `h.bump()` meets no live loan of `h`'s state. Before decision 12625 the store went on to all `p` reaches, so the loan `peek`'s declaration may lend was live after every later use, and the call was R-Bound.
//~ OUTCOME value 0
effect Rd { tail op peek(x: &Int) -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd {
    tail peek(x: &Int) { x } tail bump() { self.n = self.n +% 1 }
}
struct R: forget { p: &Int, q: &Int, n: Int }
fn f[h: Rd](p: R, y: &Int) -> Int {
    p.p = h.peek(y);
    h.bump();
    0
}
fn main() -> Int { let z = 1; with h = H(1) { f[h](R { p: &z, q: &z, n: 0 }, &z) } }
