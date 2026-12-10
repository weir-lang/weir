// corpus.md §5.W.17 R-reflect-param-missing-trait ❌ R-Reflect

// `U: reflect struct(Hash)` does not promise a canonical `Eq` for `U`'s fields, which `DeriveEq<U>` needs (R-Reflect clause 1). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
effect Hash<Self_> { tail op hash(__self: &Self_) -> Int; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler HashInt for Hash<Int> { tail hash(__self: &Int) { *__self } }
canon Hash<Int> = HashInt;
handler DeriveEq<T: reflect struct(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        comptime for f in fields<T>() {
            let same = with h = canon Eq<f> { h.eq(&__self.[f], &o.[f]) };
            if same { () } else { return false }
        };
        true
    }
}
struct P: forget copy { a: Int, b: Int }
// --- case ---
//~ ERROR R-Reflect @23
fn eq_via<U: reflect struct(Hash)>(a: &U, b: &U) -> Bool { with h = DeriveEq<U>() { h.eq(a, b) } }
fn main() -> Int { 0 }
