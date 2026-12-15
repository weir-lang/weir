// corpus.md §5.S.2 R-state-lend-three-instances-state-slot ❌ R-HandOut, R-Loan: `p = d.peek()` through `d`'s state, a slot of `c`'s state (`c.slot()`, `&mut self.s`) and the `&mut` it holds from `e.get()`, then `e` enters `get`, whose result writes `x`, then `*p`
// The walk to `p` passes two instances' states (`d`, then `c` by the stored `&mut` of `c`'s own field) and then a borrow made through a third (`e`'s), so `p` records all three (`Insts::and` of two in place and one more, interned): `e`'s entry after `p` was taken is another of its clauses holding the state while `p` lives, and receiver-loan reports `*p` (R-Loan clause 4, an exclusive receiver). Pins `Insts::and`'s in-place arm for two instances met by a third (decision 8204).
//~ ERROR R-HandOut @10
//~ ERROR R-HandOut @12
//~ ERROR R-HandOut @14
//~ ERROR R-Loan @21
//~ ERROR R-Loan @23
//~ UNCHECKED violation receiver-loan
effect Get { tail op get() -> &mut Int; }
handler H(mut m: &mut Int) for Get { tail get() { &mut *self.m } }
effect Slot { tail op slot() -> &mut &mut Int; }
handler C(mut s: &mut Int) for Slot { tail slot() { &mut self.s } }
effect Rd { tail op peek() -> &Int; }
handler S(mut r: &mut &mut Int) for Rd { tail peek() { &**self.r } }
fn main() -> Int {
    let x = 1;
    with e = H(&mut x) {
        with c = C(e.get()) {
            with d = S(c.slot()) {
                let p = d.peek();
                let q = e.get();
                *q = 5;
                *p
            }
        }
    }
}
