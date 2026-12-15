// corpus.md §5.S.2 R-frozen-state-four-instances ❌ R-HandOut, R-Loan: R-frozen-state-three-instances through four instances' states (`d = S(c.get())`)
// As R-frozen-state-three-instances: the borrows record all four instances (`Insts` interned), so receiver-loan reports `*w = 5` after `d.peek()`; before backlog L23 item 9 the run read the 5 (decision 7844).
//~ ERROR R-HandOut @9
//~ ERROR R-HandOut @11
//~ ERROR R-Loan @19
//~ ERROR R-Loan @21
//~ UNCHECKED violation receiver-loan
effect Get { tail op get() -> &mut Int; }
handler H(mut m: &mut Int) for Get { tail get() { &mut *self.m } }
effect Rd { tail op peek() -> &Int; tail op put() -> &mut Int; }
handler S(mut r: &mut Int) for Rd { tail peek() { &*self.r } tail put() { &mut *self.r } }
fn main() -> Int {
    let x = 1;
    with a = H(&mut x) {
        with b = H(a.get()) {
            with c = H(b.get()) {
                with d = S(c.get()) {
                    let w = d.put();
                    let p = d.peek();
                    *w = 5;
                    *p
                }
            }
        }
    }
}
