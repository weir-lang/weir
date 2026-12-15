// corpus.md §5.S.2 R-state-lend-four-instances-outer-entered ❌ R-HandOut, R-Loan: R-state-lend-three-instances-outer-entered through four instances' states (`d = S(c.get())`), the outermost `a` entered
// `p = d.peek()` records `d` and then the three instances the `&mut` in `d`'s state was made through (`Insts::and` of one in place and an interned set, which adds every instance the set names): `a`'s entry after `p` was taken is another of its clauses holding the state while `p` lives, so receiver-loan reports `*p` (R-Loan clause 4, an exclusive receiver), not the frozen-referent a borrow naming `d` alone would meet (decision 8204).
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
                    let p = d.peek();
                    let q = a.get();
                    *q = 5;
                    *p
                }
            }
        }
    }
}
