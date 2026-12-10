// corpus.md §5.S.2 R-loan-delta-same-mut ❌ R-Loan clause 27's obligation: the `&mut n` an instance in `G`'s row holds, given to `G`'s state too
// The `with` hands `&mut n` beside `h`, whose state holds `&mut n`: `h`'s loan ends there, and supplying `h` uses it (decision 9630). Unchecked, `both` reads `n` through `r` while `h`'s clause writes it: noalias. The clause itself is no longer refused: `h` is apart from what `G`'s code receives.
//~ ERROR R-Loan @13
//~ UNCHECKED violation noalias
effect Bump { tail op bump() -> Unit; }
effect Sink { tail op put(v: Int) -> Unit; }
fn both[b: Bump](r: &mut Int) -> Unit { b.bump(); *r = *r +% 1; () }
handler B(mut m: &mut Int) for Bump { tail bump() { *self.m = *self.m +% 1 } }
handler G[b: Bump](mut out: &mut Int) for Sink { tail put(v: Int) { both[b](self.out) } }
fn main() -> Int {
    let n = 0;
    with h = B(&mut n) {
        with g = G[h](&mut n) { g.put(1) }
    };
    n
}
