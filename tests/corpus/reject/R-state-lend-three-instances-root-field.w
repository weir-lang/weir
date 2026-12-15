// corpus.md §5.S.2 R-state-lend-three-instances-root-field ❌ R-HandOut, R-Loan: `w = d.put()` reborrows `c.x`, a field of `c`'s own state, through the states of `d` and `e` (`e = H(c.getx())`, `d = S(e.get())`); `c.bump()` enters another clause of `c`, then `*w = 5`
// A borrow through three instances' states records none of them (`Insts::NONE`, decision 7841), but one whose place is a field of an instance's state is checked against that instance (`check_access`'s root, decision 7840): receiver-loan at `*w = 5`. Kills the mutant deleting `check_access`'s `Root::Inst` arm, under which the run ended `value 5` (decision 7844).
//~ ERROR R-HandOut @9
//~ ERROR R-HandOut @11
//~ ERROR R-HandOut @13
//~ ERROR R-Loan @19
//~ UNCHECKED violation receiver-loan
effect Gx { tail op getx() -> &mut Int; tail op bump() -> Unit; }
handler C(mut x: Int) for Gx { tail getx() { &mut self.x } tail bump() { self.x = 9 } }
effect Get { tail op get() -> &mut Int; }
handler H(mut m: &mut Int) for Get { tail get() { &mut *self.m } }
effect Rd { tail op put() -> &mut Int; }
handler S(mut r: &mut Int) for Rd { tail put() { &mut *self.r } }
fn main() -> Int {
    with c = C(1) {
        with e = H(c.getx()) {
            with d = S(e.get()) {
                let w = d.put();
                c.bump();
                *w = 5;
                *w
            }
        }
    }
}
