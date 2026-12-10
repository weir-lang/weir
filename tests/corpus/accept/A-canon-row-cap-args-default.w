// corpus.md §5.K.168 A-canon-row-cap-args-default ✅ R-Canon: R-canon-row-cap-args with the row capability written at its effect's defaults, `b: Get<Int>`: the instance an installation supplies
// Decision 3948's boundary: a row capability's arguments, defaults filled, are the row effect's defaults, so `b` is the installation's `gi`. Value 5.
//~ OUTCOME value 5
effect Get<T = Int> { tail op get() -> T; }
effect Show<Self_> { tail op show(x: &Self_) -> Int row { Get }; }
struct K: forget copy { k: Int }
handler ShowK[b: Get<Int>] for Show<K> { tail show(x: &K) { b.get() } }
canon Show<K> = ShowK;
handler GI(v: Int) for Get { tail get() { self.v } }
fn main() -> Int {
    let k = K { k: 1 };
    with gi = GI(5) {
        with h = canon Show<K>[gi] { h.show(&k) }
    }
}
