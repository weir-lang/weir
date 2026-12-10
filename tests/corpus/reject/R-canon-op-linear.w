// corpus.md §5.W.17 R-canon-op-linear ❌ R-Canon

// A trait effect's ops are `tail` or `fallible`: a `linear` op would suspend the installation's body (R-Canon clause 2). Static only.
// --- shared setup ---
effect Next<Self_> { linear op next() -> Self_; }
handler NextInt for Next<Int> { linear next() cont k { resume k(1) } }
// --- case ---
//~ ERROR R-Canon @5
canon Next<Int> = NextInt;
fn main() -> Int { 0 }
