// corpus.md §5.S.2 R-frozen-state-three-instances ❌ R-HandOut, R-Loan: `c = S(b.get())`, `b = H(a.get())`, `a = H(&mut x)`: `w = c.put()` and `p = c.peek()` reborrow `x` through three instances' states; `*w = 5`, then `*p`
// A borrow through three or more instances' states records each of them (`Insts` holds two in place and interns more, backlog L23 item 9), so `w` (through `c`, `b`, `a`) is checked against `c`'s entry by `c.peek()` after it was taken: receiver-loan reports `*w = 5` (R-Loan clause 4, an exclusive receiver). Before, the walk past three states recorded none (`Insts::NONE`, decision 7841: never fresh, checked by no monitor) and the run read the 5 (decision 7844's open blind spot (a')).
//~ ERROR R-HandOut @9
//~ ERROR R-HandOut @11
//~ ERROR R-Loan @18
//~ ERROR R-Loan @20
//~ UNCHECKED violation receiver-loan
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
                let p = c.peek();
                *w = 5;
                *p
            }
        }
    }
}
