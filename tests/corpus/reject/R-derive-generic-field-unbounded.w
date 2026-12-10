// corpus.md §5.W.17 R-derive-generic-field-unbounded ❌ R-Reflect

// Without `A: canon(Eq)` on the declaration, a field of type `A` has no canonical `Eq` at every instance, so `DeriveEq<Pair<A>>` cannot serve `Pair<A>` (R-Reflect clause 3). Static only.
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
// --- case ---
//~ ERROR R-Reflect @35
canon<A> Eq<Pair<A>> = DeriveEq<Pair<A>>;
fn main() -> Int { 0 }
