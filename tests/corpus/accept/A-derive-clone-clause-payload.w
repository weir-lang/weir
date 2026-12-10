// corpus.md §5.W.17 A-derive-clone-clause-payload ✅ R-HandOut clause 7, R-ShapeStable: A-derive-clone-enum with the `comptime match` in `DeriveClone`'s clause; `clone`'s declared result `Self_` writes no borrow, so each field's copy, an op result computed from a borrow of `__self`'s payload, holds what that payload holds, never the payload (decision 4096; formerly R-ShapeStable, decision 823's precision limit)
// `h.clone(&p.[f])` performs `Clone<f>.clone`, whose result is unlent (R-HandOut clause 7): at the perform it borrows what `p.[f]` holds, not `p.[f]`, so the clause's value borrows into no enum payload and no shape change could invalidate it (R-ShapeStable). Before clause 7 the value was taken to borrow the payload. Both shapes are equal clones: value true.
//~ OUTCOME value true
// --- shared setup ---
effect Clone<Self_> { tail op clone(__self: &Self_) -> Self_; }
handler CloneInt for Clone<Int> { tail clone(__self: &Int) { *__self } }
canon Clone<Int> = CloneInt;
struct Res: destruct { n: Int } drop { event("drop") }
handler CloneRes for Clone<Res> { tail clone(__self: &Res) { Res { n: __self.n } } }
canon Clone<Res> = CloneRes;
handler DeriveClone<T: reflect(Clone)> for Clone<T> {
    tail clone(__self: &T) {
        comptime match &*__self {
            [v](p) => [v] { [f]: with h = canon Clone<f> { h.clone(&p.[f]) } },
        }
    }
}
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler EqRes for Eq<Res> { tail eq(__self: &Res, o: &Res) { __self.n == o.n } }
canon Eq<Res> = EqRes;
handler DeriveEq<T: reflect(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        comptime match &*__self {
            [v](a) => match &*o {
                [v](b) => {
                    comptime for f in v.fields() {
                        let same = with h = canon Eq<f> { h.eq(&a.[f], &b.[f]) };
                        if same { () } else { return false }
                    };
                    true
                },
                _ => false,
            },
        }
    }
}
enum Shape: destruct { Dot, Seg(Res, Int) }
canon Eq<Shape> = DeriveEq<Shape>;
// --- case ---
canon Clone<Shape> = DeriveClone<Shape>;
fn main() -> Bool {
    let s = Seg(Res { n: 4 }, 9);
    let c = with h = canon Clone<Shape> { h.clone(&s) };
    let same = with h = canon Eq<Shape> { h.eq(&s, &c) };
    destroy s;
    destroy c;
    same
}
