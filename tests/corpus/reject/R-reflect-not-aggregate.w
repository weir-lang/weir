// corpus.md §5.W.17 R-reflect-not-aggregate ❌ R-Reflect

// `Int` is neither a struct nor an enum, so it has no declaration to reflect (R-Reflect clause 1). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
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
// --- case ---
//~ ERROR R-Reflect @33
canon Eq<Int> = DeriveEq<Int>;
fn main() -> Int { 0 }
