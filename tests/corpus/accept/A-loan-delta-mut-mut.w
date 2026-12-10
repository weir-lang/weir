// corpus.md §5.S.2 A-loan-delta-mut-mut ✅ value 1: A-loan-delta-call through state holding `&mut &mut Int`, read shared beside the capability (R-Loan clause 27)
// `rd[c](&**self.out)` hands a shared borrow of what the state's `&mut` points to beside `c`: under the state's own `&mut`, `*self` holds an `&mut`, which `c`'s instance wrote when it stood on `*self`; a Δ_inst instance writes nothing the clause received (decision 9630). Then the clause writes through it.
//~ OUTCOME value 1
effect Bump { tail op bump() -> Unit; }
effect Sink { tail op put(v: Int) -> Unit; }
fn rd[c: Bump](r: &Int) -> Int { let x = *r; c.bump(); x +% *r }
handler B(mut m: &mut Int) for Bump { tail bump() { *self.m = *self.m +% 1 } }
handler G[c: Bump](mut out: &mut &mut Int) for Sink { tail put(v: Int) { let y = rd[c](&**self.out); **self.out = y; () } }
fn main() -> Int {
    let n = 0;
    let m = 0;
    with h = B(&mut m) {
        let r = &mut n;
        with g = G[h](&mut r) { g.put(1) }
    };
    n +% m
}
