// corpus.md §5.W.17 A-derive-generic-field-bound ✅ R-Reflect, R-Canon: a field of a type-parameter type resolves through the bounds of the `canon` declaration

// `Pair<A>`'s fields have type `A`. `canon<A: canon(Eq)> Eq<Pair<A>> = DeriveEq<Pair<A>>` names `DeriveEq` at `Pair<A>`, and R-Reflect clause 3 resolves `canon Eq<A>` through the declaration's own bound; the installation at `Pair<Int>` resolves the field's `EqInt` at run time. Value true.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler EqBox<T>[e: Eq<T>] for Eq<Box[_] T> {
    tail eq(__self: &Box[_] T, o: &Box[_] T) { e.eq(&**__self, &**o) }
}
canon<T: canon(Eq)> Eq<Box[_] T> = EqBox<T>;
handler DeriveEq<T: reflect(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        comptime for v in variants<T>() {
            match &*__self {
                [v](a) => match &*o {
                    [v](b) => {
                        comptime for f in v.fields() {
                            let same = with h = canon Eq<f> { h.eq(&a.[f], &b.[f]) };
                            if same { () } else { return false }
                        };
                        return true
                    },
                    _ => return false,
                },
                _ => (),
            }
        };
        false
    }
}
struct Pair<A>: forget { l: A, r: A }
canon<A: canon(Eq)> Eq<Pair<A>> = DeriveEq<Pair<A>>;
// --- case ---
//~ OUTCOME value true
fn main() -> Bool {
    let p = Pair<Int> { l: 1, r: 2 };
    let q = Pair<Int> { l: 1, r: 2 };
    with h = canon Eq<Pair<Int>> { h.eq(&p, &q) }
}
