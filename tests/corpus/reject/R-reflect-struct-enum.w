// corpus.md §5.W.17 R-reflect-struct-enum ❌ R-Reflect

// `reflect struct(B̄)` admits structs only (decision 500): `fields<T>()` of an enum has no one variant to range over (R-Reflect clause 1). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler DeriveEq<T: reflect struct(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        comptime for f in fields<T>() {
            let same = with h = canon Eq<f> { h.eq(&__self.[f], &o.[f]) };
            if same { () } else { return false }
        };
        true
    }
}
enum E: forget copy { A(Int), B }
// --- case ---
//~ ERROR R-Reflect @20
canon Eq<E> = DeriveEq<E>;
fn main() -> Int { 0 }
