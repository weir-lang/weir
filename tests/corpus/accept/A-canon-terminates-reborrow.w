// corpus.md §5.W.17 A-canon-terminates-reborrow ✅ R-Canon: a canonical clause of a `terminates` op descends through `let` reborrows, a by-borrow `match` of one and a `Box` field's contents (decision 3815)
// `let w = &*__self` and `let q = &w.m` are followed as the places they borrow (the surface's `match self` elaborates to such a `let`), so `x`, bound by `match &*q`, borrows a payload field of `w.m`, and `&*w.b` is the contents of `W`'s `Box[home] V` field: each perform hands `eq` a strict part of what `__self` borrows, and `EqW`'s and `EqV`'s cycle through every `Eq` handler descends the frozen value and ends (R-Canon clause 9). Value true.
//~ OUTCOME value true
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
struct V: forget { v: Int }
handler EqV for Eq<V> {
    tail eq(__self: &V, o: &V) { with h = canon Eq<Int> { h.eq(&__self.v, &o.v) } }
}
canon Eq<V> = EqV;
struct W: destruct { n: Int, b: Box[home] V, m: Option<Int> }
handler EqW for Eq<W> {
    tail eq(__self: &W, o: &W) {
        let w = &*__self;
        let q = &w.m;
        let same = match &*q {
            Some(x) => match &o.m {
                Some(y) => with h = canon Eq<Int> { h.eq(x, y) },
                None => false,
            },
            None => match &o.m {
                Some(y) => false,
                None => true,
            },
        };
        if same { with h = canon Eq<V> { h.eq(&*w.b, &*o.b) } } else { false }
    }
}
canon Eq<W> = EqW;
fn main[al: Alloc, fr: Free]() -> Bool {
    let s = W { n: 1, b: new[al] V { v: 2 }, m: Some<Int>(3) };
    let t = W { n: 1, b: new[al] V { v: 2 }, m: Some<Int>(3) };
    let r = with h = canon Eq<W> { h.eq(&s, &t) };
    destroy s;
    destroy t;
    r
}
