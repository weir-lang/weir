// corpus.md §5.K.208 R-hand-out-of-a-mutable-borrow-in-two-handlers ❌ R-HandOut: each clause lends an `&mut` in its state again and hands it out for longer than its call
// Found by breaking the self-hosted check: with a mutant of `state` (entering.weir) it told otherwise, and no other case showed it.
//~ ERROR R-HandOut @8
//~ ERROR R-HandOut @11
//~ ERROR R-HandOut @12
//~ UNCHECKED outcome
effect Get { tail op get() -> &mut Int; }
handler H(mut m: &mut Int) for Get { tail get() { &mut *self.m } }
effect Rd { tail op peek() -> &Int; tail op put() -> &mut Int; }
handler S(mut r: &mut Int) for Rd {
    tail peek() { &*self.r }
    tail put() { &mut *self.r }
}
fn main() -> Int {
    let x = 0;
    with h = H(&mut x) {
        with g = S(h.get()) {
            let w = g.put();
            let p = g.peek();
            0
        }
    }
}
