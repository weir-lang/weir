// corpus.md §5.S.2 A-loan-delta-call ✅ value 3: a clause hands its state's `&mut` and its row's capability, whose clauses write another place, to one call (R-Loan clause 27)
// `both[c](self.out)` reads `*r`, bumps through `c` and writes `*r`: `c`'s instance, made before the `with` from `&mut m`, writes `m`, never `n`, which the `with` lends to `G`'s state beside `c` (decision 9630). Two puts: `n` 2 and `m` 2.
//~ OUTCOME value 4
effect Bump { tail op bump() -> Unit; }
effect Sink { tail op put(v: Int) -> Unit; }
fn both[c: Bump](r: &mut Int) -> Unit { let x = *r; c.bump(); *r = x +% 1; () }
handler B(mut m: &mut Int) for Bump { tail bump() { *self.m = *self.m +% 1 } }
handler G[c: Bump](mut out: &mut Int) for Sink { tail put(v: Int) { both[c](self.out) } }
fn main() -> Int {
    let n = 0;
    let m = 0;
    with h = B(&mut m) {
        with g = G[h](&mut n) { g.put(1); g.put(2) }
    };
    n +% m
}
