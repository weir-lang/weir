// corpus.md §5.W.17 A-reflect-param-subset ✅ R-Reflect: a type parameter bounded `reflect struct(Eq, Hash)` instantiates one bounded `reflect struct(Eq)`

// `eq_via<U: reflect struct(Eq, Hash)>` installs `DeriveEq<U>` directly: `U`'s bound names a superset of what `DeriveEq` needs, and `struct` too (R-Reflect clause 1). Value true.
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
//~ OUTCOME value true
fn eq_via<U: reflect struct(Eq, Hash)>(a: &U, b: &U) -> Bool { with h = DeriveEq<U>() { h.eq(a, b) } }
fn main() -> Bool {
    let p = P { a: 1, b: 2 };
    eq_via<P>(&p, &p)
}
