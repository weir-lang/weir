// corpus.md §5.K.3 A-destroy-caps-free-first ✅ R-DropRow clause 9: `destroy[fb] t` reclaims `t`'s heap box through `fb`, the first `Free` of `caps` serving `heap`, though `fa` is innermost
// R-destroy-caps-free-first-loan's neighbour: `fb` enters no handler `p` borrows, and the trace shows the reclaim took `caps` first (decision 2161).
//~ OUTCOME value 1
//~ TRACE fb
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
handler FA[up: Free, r: Rd] for Free region up { tail free(p: Mem[_]) { r.bump(); up.free(p) } }
handler FB[up: Free] for Free region up { tail free(p: Mem[_]) { event("fb"); up.free(p) } }
struct P: forget { x: Int }
struct Two: destruct { b: Box[heap] P }
fn main[al: Alloc, fr: Free]() -> Int {
    with h = H(1, 0) { with fb = FB[fr] { with fa = FA[fr, h] {
        let t = Two { b: new[al] P { x: 1 } }; let p = h.peek(); destroy[fb] t; *p
    } } }
}
