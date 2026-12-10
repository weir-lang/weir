// corpus.md §5.K.67 A-store-through-reassigned-param-clause ✅ R-store-through-reassigned-param-clause's neighbour: the clause stores what the handler's field borrows through `p`, then reassigns `p`, and the op declares no parameter `keep`
// Decision 3663. Rejected before it (R-HandOut): `p`'s origins after `p = p2` reached `p2`'s referent, read as a store of `p2` through `p`. `self.r` points at `y`, which outlives the `with`. Value 2.
//~ OUTCOME value 2
effect E { tail op put(p: &mut &Int, p2: &mut &Int) -> Unit; }
handler H(r: &Int) for E {
    tail put(p: &mut &Int, p2: &mut &Int) {
        *p = self.r;
        p = p2;
    }
}
fn main() -> Int {
    let z = 1;
    let y = 2;
    let r = &z;
    let r2 = &z;
    with h = H(&y) { h.put(&mut r, &mut r2) };
    *r
}
