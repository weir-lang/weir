// corpus.md §5.S.2 R-frozen-state-op-results-inner-instance ❌ R-HandOut, R-Loan: a second instance `g = S(h.get())` holds an `&mut` reborrowed from `h`'s state; `w = g.get()` and `p = h.peek()` both reach `x`, and `**p` is read after `*w = 5`
// `p` borrows `h`'s state, whose `&mut x` the result `h.get()` stored in `g` reborrows: `p`'s loan reborrows `x` and ends the exclusive loan of `h.get()` (R-Loan clause 14; decision 7354), so the use of `w`, made through `g`'s state, is R-Loan. Accepted before. Unchecked: frozen-referent at `**p`.
// Decision 7805: `g`, built on `h.get()`, borrows `h`'s state, so `h.peek()` inside `g`'s `with` is R-Loan too (clause 1), beside `w`'s ended loan. Unchecked since decision 7841, receiver-loan fires before the frozen-referent read above: `w`, made through `g`'s and `h`'s states, is one of each, used after `h.peek()` entered `h`.
//~ ERROR R-HandOut @14
//~ ERROR R-HandOut @15
//~ ERROR R-Loan @22
//~ ERROR R-Loan @24
//~ UNCHECKED violation receiver-loan
effect Rd {
    tail op peek() -> &&mut Int;
    tail op get() -> &mut Int;
}
handler S(mut m: &mut Int) for Rd {
    tail peek() { &self.m }
    tail get() { &mut *self.m }
}
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) {
        with g = S(h.get()) {
            let w = g.get();
            let p = h.peek();
            *w = 5;
            **p
        }
    }
}
