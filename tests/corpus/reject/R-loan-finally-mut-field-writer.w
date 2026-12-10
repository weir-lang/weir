// corpus.md §5.S.2 R-loan-finally-mut-field-writer ❌ R-Loan: R-loan-state-mut-field-writer in `finally`, the field `mut m: &mut &mut Int` (hole 7690)
// `finally` holds the state as a clause does: the call writes through the field's `&mut` into `*self` and on through the `&mut` stored there. Unchecked, frozen-referent fires at the read.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
fn set(m: &mut &mut &mut Int) -> Unit { ***m = 5 }
effect Poke { tail op poke() -> Int; }
handler HM(mut m: &mut &mut Int) for Poke {
    tail poke() { 0 }
    finally {
        let s = &**self.m;
        set(&mut self.m);
        let v = *s;
    }
}
fn main() -> Int {
    let n = 0;
    let p = &mut n;
    let v = with c = HM(&mut p) { c.poke() };
    v
}
