// corpus.md §5.W.17 R-canon-handler-mismatch ❌ R-Canon

// `EqInt` handles `Eq<Int>`, not `Eq<Bool>`: a `canon` declaration's handler at its arguments handles the declared effect at the declared arguments (R-Canon clause 1). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
// --- case ---
//~ ERROR R-Canon @10
canon Eq<Bool> = EqInt;
fn main() -> Int { 0 }
