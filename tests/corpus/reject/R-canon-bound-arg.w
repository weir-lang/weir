// corpus.md §5.W.17 R-canon-bound-arg ❌ R-Canon

// `same<Bool>` instantiates `T: canon(Eq)` at `Bool`, which no canonical handler serves: the bound is checked at the instantiation (R-Canon clause 5). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
fn same<T: canon(Eq)>(a: &T, b: &T) -> Bool { with h = canon Eq<T> { h.eq(a, b) } }
// --- case ---
//~ ERROR R-Canon @13
fn main() -> Bool {
    let b = true;
    same<Bool>(&b, &b)
}
