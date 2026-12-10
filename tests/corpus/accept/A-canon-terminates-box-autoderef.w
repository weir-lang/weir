// corpus.md §5.W.17 A-canon-terminates-box-autoderef ✅ R-Canon: `x.f` and `x.[f]` read through a `Box` as `(*x).f` does, so clause 9 follows them as strict parts (decision 3852; formerly R-Canon)
// `EqBoxed`'s `__self.[f]` and `EqK`'s `__self.b.v` auto-dereference a `Box` (W-FieldLoop, W-Type): the box's contents are a strict part, as in `(**__self).[f]` and `(*__self.b).v` (A-canon-terminates-reborrow), so each handler's cycle through every `Eq` handler descends (R-Canon clause 9). Before, a projection's base had to be a struct or a type parameter, and both declarations were R-Canon. Value true.
//~ OUTCOME value true
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler EqBoxed<T: reflect struct(Eq)> for Eq<Box[_] T> {
    tail eq(__self: &Box[_] T, o: &Box[_] T) {
        comptime for f in fields<T>() {
            let same = with h = canon Eq<f> { h.eq(&__self.[f], &o.[f]) };
            if same { () } else { return false }
        };
        true
    }
}
canon<T: reflect struct(Eq)> Eq<Box[_] T> = EqBoxed<T>;
struct V: forget copy { v: Int }
struct K: destruct { k: Int, b: Box[home] V }
handler EqK for Eq<K> {
    tail eq(__self: &K, o: &K) { with h = canon Eq<Int> { h.eq(&__self.b.v, &o.b.v) } }
}
canon Eq<K> = EqK;
fn main[al: Alloc, fr: Free]() -> Bool {
    let x = K { k: 1, b: new[al] V { v: 2 } };
    let y = K { k: 1, b: new[al] V { v: 2 } };
    let a = with h = canon Eq<K> { h.eq(&x, &y) };
    let b = with h = canon Eq<Box[heap] V> { h.eq(&x.b, &y.b) };
    destroy x;
    destroy y;
    if a { b } else { false }
}
