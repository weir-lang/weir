// corpus.md §5.S.2 A-loan-state-shared-after-mut-field ✅ value 1: R-loan-state-shared-ends-mut-field's neighbour, the shared borrow of the state field taken after the `&mut`'s last use (decision 7335)
// `m` is dead when `&self.a` ends it (R-Loan clause 14), so nothing ended is used.
//~ OUTCOME value 1
effect Poke { tail op poke() -> Int; }
handler HP(mut a: Int, mut b: Int) for Poke {
    tail poke() {
        let m = &mut self.a;
        *m = 1;
        let s = &self.a;
        *s
    }
}
fn main() -> Int { with c = HP(0, 0) { c.poke() } }
