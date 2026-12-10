// corpus.md §5.W.17 A-canon-args-not-crossed ✅ R-Escape, R-Spawn: a perform on a canonical installation crosses no arguments

// The trait bound's clauses store no argument through another parameter (`OpResult::args`, decision 503), so `h.eq(a, b)` does not make `*a` reach `*b`, and performing it twice hands on no writer of storage another argument reaches. The same holds of `EqInt` installed by name in `main`. Value true.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
// --- case ---
//~ OUTCOME value true
fn twice<T: canon(Eq)>(a: &T, b: &T) -> Bool { with h = canon Eq<T> { let x = h.eq(a, b); h.eq(a, b) } }
fn main() -> Bool {
    let i = 1;
    let j = 1;
    let named = with h = EqInt() { let x = h.eq(&i, &j); h.eq(&i, &j) };
    if named { twice<Int>(&i, &j) } else { false }
}
