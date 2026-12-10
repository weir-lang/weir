// corpus.md §5.K.168 A-canon-row-cap-two-effects ✅ R-Canon: A-canon-row-cap-args-default with two row effects at the same (empty) arguments: the installation's `[ga, gb]` hands each row capability the instance of its own effect, `a` the `GetA` 1 and `b` the `GetB` 10; `a.get() +% a.get() +% b.get()` tells a swap apart
// Decision 3990: `install_canon` matches a row capability's instance by effect and arguments both; matched by arguments alone, `a` took `gb` and `b` took `ga`, and `main` ended `value 21`. Value 12.
//~ OUTCOME value 12
effect GetA { tail op get() -> Int; }
effect GetB { tail op get() -> Int; }
effect Show<Self_> { tail op show(x: &Self_) -> Int row { GetA, GetB }; }
struct K: forget copy { k: Int }
handler ShowK[a: GetA, b: GetB] for Show<K> { tail show(x: &K) { a.get() +% a.get() +% b.get() } }
canon Show<K> = ShowK;
handler HA(v: Int) for GetA { tail get() { self.v } }
handler HB(v: Int) for GetB { tail get() { self.v } }
fn main() -> Int {
    let k = K { k: 1 };
    with ga = HA(1) {
        with gb = HB(10) {
            with h = canon Show<K>[ga, gb] { h.show(&k) }
        }
    }
}
