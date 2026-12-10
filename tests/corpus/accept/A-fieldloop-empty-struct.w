// corpus.md §5.W.17 A-fieldloop-empty-struct ✅ W-FieldLoop: a field loop may run no iteration

// `Empty` has no fields, so `DeriveEq<Empty>`'s loop runs no iteration: the loop is checked as one that may end at once, on its entry flow (W-FieldLoop clause 3). Value true.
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
struct Empty: forget copy {}
canon Eq<Empty> = DeriveEq<Empty>;
// --- case ---
//~ OUTCOME value true
fn main() -> Bool {
    let e = Empty {};
    with h = canon Eq<Empty> { h.eq(&e, &e) }
}
