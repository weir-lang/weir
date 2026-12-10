// corpus.md §5.W.17 R-derive-field-no-impl ❌ R-Reflect

// `P`'s field `b: Bool` has no canonical `Eq`, so `DeriveEq<P>` cannot serve `P` (R-Reflect clause 3), reported at the `canon` declaration that names it. Static only.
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
struct P: forget copy { a: Int, b: Bool }
// --- case ---
//~ ERROR R-Reflect @20
canon Eq<P> = DeriveEq<P>;
fn main() -> Bool {
    let p = P { a: 1, b: true };
    with h = canon Eq<P> { h.eq(&p, &p) }
}
//| struct P: copy { a: Int, b: Bool }
//| impl Eq for P = DeriveEq;
