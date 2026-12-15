// corpus.md §5.S.2 R-state-lend-three-instances-outer-entered ❌ R-HandOut, R-Loan: `p = c.peek()` through three instances' states, then the outermost `a` enters `get`, whose result writes `x`, then `*p`
// `p` records `a` as the third instance it passed (`Insts` interned): `a`'s entry after `p` was taken is another of its clauses holding the state while `p` lives, so receiver-loan reports `*p` (R-Loan clause 4, an exclusive receiver). Before backlog L23 item 9 a walk past three states named no instance and the run read the 5.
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
                let p = c.peek();
                let q = a.get();
                *q = 5;
                *p
            }
        }
    }
}
