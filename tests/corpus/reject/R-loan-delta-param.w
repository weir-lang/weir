// corpus.md §5.S.2 R-loan-delta-param ❌ R-Loan clause 27's obligation at the caller: a function installing `G[c](r)` from its parameters, called with an instance holding what `r` lends
// `install` takes `c` and `r` for distinct storage (clause 11), so its `with` meets nothing; `main`'s call hands `r` beside `h`, which holds `&mut *r` (decision 9630). Unchecked: frozen-referent, as R-loan-delta-reborrow.
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
effect Bump { tail op bump() -> Unit; }
effect Sink { tail op put(v: Int) -> Unit; }
fn both[b: Bump](r: &mut Int) -> Unit { let s = &*r; b.bump(); let y = *s; () }
handler B(mut m: &mut Int) for Bump { tail bump() { *self.m = *self.m +% 1 } }
handler G[b: Bump](mut out: &mut Int) for Sink { tail put(v: Int) { both[b](self.out) } }
fn install[b: Bump](r: &mut Int) -> Unit { with g = G[b](r) { g.put(1) } }
fn main() -> Int {
    let n = 0;
    let r = &mut n;
    with h = B(r) { install[h](r) };
    n
}
