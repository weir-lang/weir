// corpus.md §5.S.2 R-loan-delta-outer-shared ❌ R-Loan clause 27's obligation: an instance in `G`'s row whose state holds `&n`, beside `G(&mut n)`
// `&mut n` ends `h`'s shared loan `&n`, and the `with` hands it beside `h`, which reaches `n` (decision 9630). Unchecked, `both` writes `n` through `r` while `h`'s clause reads it: noalias.
//~ ERROR R-Loan @13
//~ UNCHECKED violation noalias
effect Peek { tail op peek() -> Int; }
effect Sink { tail op put(v: Int) -> Unit; }
fn both[p: Peek](r: &mut Int) -> Int { let x = p.peek(); *r = 7; x }
handler P(m: &Int) for Peek { tail peek() { *self.m } }
handler G[p: Peek](mut out: &mut Int) for Sink { tail put(v: Int) { let x = both[p](self.out); () } }
fn main() -> Int {
    let n = 0;
    with h = P(&n) {
        with g = G[h](&mut n) { g.put(1) }
    };
    n
}
