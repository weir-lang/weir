// corpus.md §5.K.168 A-canon-row-cap-at-param ✅ R-Canon: a canonical handler's row capability written at its type parameter, `ShowW<T>[g: Get<T>]` declared `canon Show<W<Int>> = ShowW<Int>`: `Get` is no trait effect, so `g` is the row's `Get` (at `Int`, its default) that the installation supplies, not a nested canonical installation
// Decision 3990: `canon_caps` makes a capability a nested trait capability only when it is at a type parameter *and* its effect is a trait effect; with either alone (or every effect a trait effect) `g` was taken as `canon Get<Int>`, which no declaration serves: R-Canon at the declaration, and the run found none to install. Value 5.
//~ OUTCOME value 5
effect Get<T = Int> { tail op get() -> Int; }
effect Show<Self_> { tail op show(x: &Self_) -> Int row { Get }; }
struct W<T>: forget { w: T }
handler ShowW<T>[g: Get<T>] for Show<W<T>> { tail show(x: &W<T>) { g.get() } }
canon Show<W<Int>> = ShowW<Int>;
handler GI(v: Int) for Get { tail get() { self.v } }
fn main() -> Int {
    let k = W<Int> { w: 1 };
    with gi = GI(5) {
        with h = canon Show<W<Int>>[gi] { h.show(&k) }
    }
}
