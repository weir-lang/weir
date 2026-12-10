// corpus.md §5.K.67 R-store-through-reassigned-param-clause ❌ R-Store: R-store-through-reassigned-param in a `tail` clause whose op declares the other parameter `keep`
// Decision 3663 (hole, found by review during the R-Escape simplification attempt, decision 3660). The clause's exit walked from `p`'s current origins too, `p2`'s referent, which `keep` admits; without `keep` the same walk reported a store of `p2` through `p` (R-HandOut) that never happened. Borrow-liveness monitor.
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
effect E { tail op put(p: &mut &Int, p2: keep &mut &Int) -> Unit; }
handler H for E {
    tail put(p: &mut &Int, p2: &mut &Int) {
        let x = 5;
        *p = &x;
        p = p2;
    }
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    let r2 = &z;
    with h = H { h.put(&mut r, &mut r2) };
    *r
}
