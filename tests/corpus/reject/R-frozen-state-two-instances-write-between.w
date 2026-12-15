// corpus.md §5.S.2 R-frozen-state-two-instances-write-between ❌ R-HandOut, R-Loan: `g = S(h.get())` holds an `&mut x` lent through `h`'s state; `w = g.put()` and `p = g.peek()` reborrow `x` through both instances' states, `*w = 5` writes it and `*p` reads it
// A borrow through two instances' states is one of each (decision 7841): `w` records `h` and `g`, and its use after `g.peek()` entered `g` is receiver-loan. Before, such a borrow recorded no instance and was never fresh, so the run ended `value 5` unseen (decisions 7108 (3), 7259; spikes/r7100-monitor-handles/triage/two-inst-unseen.w).
//~ ERROR R-HandOut @9
//~ ERROR R-HandOut @11
//~ ERROR R-Loan @17
//~ ERROR R-Loan @19
//~ UNCHECKED violation receiver-loan
effect Get { tail op get() -> &mut Int; }
handler H(mut m: &mut Int) for Get { tail get() { &mut *self.m } }
effect Rd { tail op peek() -> &Int; tail op put() -> &mut Int; }
handler S(mut r: &mut Int) for Rd { tail peek() { &*self.r } tail put() { &mut *self.r } }
fn main() -> Int {
    let x = 1;
    with h = H(&mut x) {
        with g = S(h.get()) {
            let w = g.put();
            let p = g.peek();
            *w = 5;
            *p
        }
    }
}
