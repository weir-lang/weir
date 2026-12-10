// corpus.md §5.S.2 R-loan-state-mut-field-writer ❌ R-Loan: a tail clause borrows `&*self.m` of its state field `mut m: &mut Int`, hands `&mut self.m` to a callee that writes through it, then reads the borrow (hole 7690)
// A call writing below a place writes what the `&mut`s held there point to (R-Loan clause 15, `write_behind`, `behind_mut`): here the place is the field, which is itself the `&mut`, and the storage behind it is `*self`. The handler's state holds its fields (`holds_mut`) and, in a clause, none of what they borrow but `*self` (`held_in`); the walk asked neither, so the call wrote nothing. As the function analogue `let s = &**x; set(&mut *x); *s`. Unchecked, frozen-referent fires at the read.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn set(m: &mut &mut Int) -> Unit { **m = 5 }
effect Poke { tail op poke() -> Int; }
handler HM(mut m: &mut Int) for Poke {
    tail poke() {
        let s = &*self.m;
        set(&mut self.m);
        *s
    }
}
fn main() -> Int {
    let n = 0;
    let v = with c = HM(&mut n) { c.poke() };
    v
}
