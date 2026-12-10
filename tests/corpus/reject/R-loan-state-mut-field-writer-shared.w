// corpus.md §5.S.2 R-loan-state-mut-field-writer-shared ❌ R-Loan, W-Type, R-SharedState: R-loan-state-mut-field-writer with a `shared` receiver, the writer two calls down (hole 7690)
// A shared receiver's state is handler state as an exclusive one's: the call writes `*self`, which `&*self.m` lends. Unchecked, frozen-referent fires at the read.
//~ ERROR R-SharedState @13
//~ ERROR W-Type @13
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
fn set(m: &mut &mut Int) -> Unit { **m = 5 }
fn set2(m: &mut &mut Int) -> Unit { set(m) }
effect Poke { tail op poke() -> Int; }
handler HM(mut m: &mut Int) for Poke shared {
    tail poke() {
        let s = &*self.m;
        set2(&mut self.m);
        *s
    }
}
fn main() -> Int {
    let n = 0;
    let v = with c = HM(&mut n) { c.poke() };
    v
}
