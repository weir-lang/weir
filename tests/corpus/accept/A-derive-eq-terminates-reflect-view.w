// corpus.md §5.W.17 A-derive-eq-terminates-reflect-view ✅ R-Canon: a derived `terminates` `Eq` descends through a `comptime match` view of `*__self`, whose binder R-Canon clause 9 follows (decision 3855)
// `comptime match &*__self { [v](a) => … }` binds `a`, a view of the value `__self` borrows, and each `eq` the clause performs is handed `&a.[f]`, a payload field of it: a strict part, so `DeriveEq`'s edge to every `Eq` handler, itself included, descends (R-Canon clause 9), and `same` takes the capability under `realtime`. A-derive-eq-terminates-struct descends by `__self.[f]`, A-derive-eq-terminates-tree through a variant loop's view; this is the `comptime match` binder's (`Bindings`, src/check/walk.rs, binds it for the arm). Value true. (kills `src/check/walk.rs:359:13: delete match arm ExprKind::ReflectMatch{scrutinee, binder, arm:body, ..} in Bindings<'a>::expr`)
//~ OUTCOME value true
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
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
enum Shape: forget copy { Dot, Seg(Int, Int) }
canon Eq<Shape> = DeriveEq<Shape>;
fn same<T>[Eq: Eq<T>](x: &T, y: &T) -> Bool within realtime { Eq.eq(x, y) }
fn main() -> Bool {
    let s = Seg(4, 9);
    let t = Seg(4, 9);
    with h = canon Eq<Shape> { same<Shape>[h](&s, &t) }
}
