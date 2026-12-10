// corpus.md §5.W.17 R-canon-unresolved ❌ R-Canon

// No `canon` declaration serves `Eq<Bool>`, so the installation resolves at no instantiation (R-Canon clause 5). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
// --- case ---
//~ ERROR R-Canon @12
fn main() -> Bool {
    let b = true;
    with h = canon Eq<Bool> { h.eq(&b, &b) }
}
