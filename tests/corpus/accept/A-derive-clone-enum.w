// corpus.md §5.W.17 A-derive-clone-enum ✅ W-FieldLoop, R-Canon: a derived `Clone` copies whichever variant `self` holds through `comptime match` and a reflected variant literal

// `clone_of` runs one arm, checked once over the abstract variant `v`, for the variant `x` holds (W-FieldLoop clause 6), and builds that variant from `canon Clone<f>` of each payload field read through the view `p` (clause 5); `Res`'s `Clone` is hand-written. `DeriveEq` compares the copy with the original, and `main` destroys both: value true, trace `drop, drop`. The arm is in a function the clause calls: a clause's value built from a view of `__self` through an abstract op result would borrow into its payload as far as the check knows (R-ShapeStable), and `clone` is not `terminates`, since through that call, which descends no value as far as the check knows, the handler lies on a cycle that need not end (R-Canon clauses 3 and 9; R-derive-clone-terminates-cycle).
// --- shared setup ---
effect Clone<Self_> { tail op clone(__self: &Self_) -> Self_; }
handler CloneInt for Clone<Int> { tail clone(__self: &Int) { *__self } }
canon Clone<Int> = CloneInt;
struct Res: destruct { n: Int } drop { event("drop") }
handler CloneRes for Clone<Res> { tail clone(__self: &Res) { Res { n: __self.n } } }
canon Clone<Res> = CloneRes;
fn clone_of<T: reflect(Clone)>(x: &T) -> T {
    comptime match &*x {
        [v](p) => [v] { [f]: with h = canon Clone<f> { h.clone(&p.[f]) } },
    }
}
handler DeriveClone<T: reflect(Clone)> for Clone<T> {
    tail clone(__self: &T) { clone_of<T>(__self) }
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
canon Clone<Shape> = DeriveClone<Shape>;
canon Eq<Shape> = DeriveEq<Shape>;
// --- case ---
//~ OUTCOME value true
//~ TRACE drop, drop
fn main() -> Bool {
    let s = Seg(Res { n: 4 }, 9);
    let c = with h = canon Clone<Shape> { h.clone(&s) };
    let same = with h = canon Eq<Shape> { h.eq(&s, &c) };
    destroy s;
    destroy c;
    same
}
//| trait Clone { fn clone(&self) -> Self; }
//| fn clone_of<T: reflect(Clone)>(x: &T) -> T {
//|     comptime match x { [v](p) => [v] { [f]: p.[f].clone() } }
//| }
//| impl DeriveClone<T: reflect(Clone)> Clone for T { fn clone(&self) -> T { clone_of(self) } }
//| enum Shape { Dot, Seg(Res, Int) }
//| impl Clone for Shape = DeriveClone;
