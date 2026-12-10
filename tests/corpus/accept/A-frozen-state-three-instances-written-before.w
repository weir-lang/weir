// corpus.md §5.S.2 A-frozen-state-three-instances-written-before ✅ value 5: `*w = 5` through three instances' states, then `p = c.peek()` and `*p`
// The write comes before the borrow through three instances' states is taken: no hit, and `c.peek()`'s entry follows `w`'s last use.
//~ OUTCOME value 5
effect Get { tail op get() -> &mut Int; }
handler H(mut m: &mut Int) for Get { tail get() { &mut *self.m } }
effect Rd { tail op peek() -> &Int; tail op put() -> &mut Int; }
handler S(mut r: &mut Int) for Rd { tail peek() { &*self.r } tail put() { &mut *self.r } }
fn main() -> Int {
    let x = 1;
    with a = H(&mut x) {
        with b = H(a.get()) {
            with c = S(b.get()) {
                let w = c.put();
                *w = 5;
                let p = c.peek();
                *p
            }
        }
    }
}
