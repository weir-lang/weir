// corpus.md §5.K.208 R-handout-of-mut-borrows-in-two-instances ❌ R-HandOut: the clauses lend what their state holds `mut`; `w`, which `put` lent, is not used after `g.peek()`, so no loan is broken by it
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
    let x = 1;
    with h = H(&mut x) {
        with g = S(h.get()) {
            let w = g.put();
            let p = g.peek();
            0
        }
    }
}
