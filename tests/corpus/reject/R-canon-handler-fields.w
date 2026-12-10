// corpus.md §5.W.17 R-canon-handler-fields ❌ R-Canon

// An installation supplies no fields and runs no `finally`, so a canonical handler has neither (R-Canon clause 1). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqTol(tol: Int) for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
// --- case ---
//~ ERROR R-Canon @9
canon Eq<Int> = EqTol;
fn main() -> Int { 0 }
