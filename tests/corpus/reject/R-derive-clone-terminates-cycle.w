// corpus.md §5.W.17 R-derive-clone-terminates-cycle ❌ R-Canon

// A-derive-clone-enum with `clone` declared `terminates`. `clone_of` installs `canon Clone<f>` for each payload field, so as far as the check knows it may run `DeriveClone` again (`Shape` could hold a `Shape` behind a `Box`). The descent through `p.[f]` happens in a function the clause calls, and a call's edge is not descending (a callee's argument is not followed: that would need a summary of what it descends), so the handler lies on a cycle that need not end (R-Canon clauses 6 and 9, reported through clause 3 at the `canon`; decisions 655, 3815), and `clone_of`, on that cycle, carries `diverge` into the clause (R-NoAmbient). Written in the clause, the arm is R-ShapeStable (A-derive-clone-enum). Static only.
// --- shared setup ---
effect Clone<Self_> { tail op clone(__self: &Self_) -> Self_ terminates; }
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
canon Eq<Shape> = DeriveEq<Shape>;
// --- case ---
//~ ERROR R-Canon @44
canon Clone<Shape> = DeriveClone<Shape>;
fn main() -> Bool {
    let s = Seg(Res { n: 4 }, 9);
    let c = with h = canon Clone<Shape> { h.clone(&s) };
    let same = with h = canon Eq<Shape> { h.eq(&s, &c) };
    destroy s;
    destroy c;
    same
}
