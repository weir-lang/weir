// corpus.md §5.S.2 R-loan-delta-reborrow ❌ R-Loan clause 27's obligation: one `&mut` reborrowed into an instance in `G`'s row and into `G`'s state
// `r` lends `n` to `h` and again to `G`: the second reborrow ends the first, which `h` holds (decision 9630). Unchecked, `both`'s shared borrow of `*r` is used after `h`'s clause writes `n`: frozen-referent.
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
effect Bump { tail op bump() -> Unit; }
effect Sink { tail op put(v: Int) -> Unit; }
fn both[b: Bump](r: &mut Int) -> Unit { let s = &*r; b.bump(); let y = *s; () }
handler B(mut m: &mut Int) for Bump { tail bump() { *self.m = *self.m +% 1 } }
handler G[b: Bump](mut out: &mut Int) for Sink { tail put(v: Int) { both[b](self.out) } }
fn main() -> Int {
    let n = 0;
    let r = &mut n;
    with h = B(r) {
        with g = G[h](r) { g.put(1) }
    };
    n
}
