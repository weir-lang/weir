// corpus.md §5.S.2 R-loan-delta-cell-lend ❌ R-HandOut, R-Loan clause 27's obligation for a field borrowing the state of an instance in `G`'s row
// `G`'s state borrows `c`'s, through `c.get()`; entering `g` enters `c` while that loan is held (clause 16; decision 9630). Unchecked, `c`'s clause runs while `G`'s borrow of its state is used: receiver-loan.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @12
//~ UNCHECKED violation receiver-loan
effect Cell { tail op get() -> &mut {self} Int; tail op set(v: Int) -> Unit; }
effect Sink { tail op put(v: Int) -> Unit; }
handler C(mut x: Int) for Cell { tail get() { &mut self.x } tail set(v: Int) { self.x = v } }
handler G[c: Cell](mut out: &mut Int) for Sink { tail put(v: Int) { let s = &*self.out; c.set(v); let y = *s; () } }
fn main() -> Int {
    with c = C(0) {
        with g = G[c](c.get()) { g.put(1) };
        0
    }
}
