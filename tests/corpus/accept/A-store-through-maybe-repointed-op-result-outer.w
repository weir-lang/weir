// corpus.md §5.K.67 A-store-through-maybe-repointed-op-result-outer ✅ R-store-through-maybe-repointed-op-result's neighbour: the borrow stored through `q` is of `z`, which outlives the `with`, wherever `q` points
// Decision 3893. Value 2.
//~ OUTCOME value 2
fn put(d: &mut &Int, v: &Int) -> Unit { *d = v }
effect E { tail op get() -> &mut &Int; }
handler H(mut r: &mut &Int) for E {
    tail get() { &mut *self.r }
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    with h = H(&mut r) {
        let x = 5;
        let w = 7;
        let y = &w;
        let q = h.get();
        if coin() { q = &mut y; } else { () };
        put(&mut *q, &z);
        **q
    };
    *r +% 1
}
