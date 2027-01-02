// corpus.md §5.W.17 R-override-more-requires ❌ R-Override: a function that runs for another requires what the other does not ask of a caller

// No caller of `Same__twice` proves `1 <= *n` (clause 4).
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
fn Same__twice<Self_>[Same: Same<Self_> row {diverge}](a: &Self_, n: usize) -> Bool { Same.same(a, a) }
handler Same__u8 for Same<u8> shared { tail same(__self: &u8, o: &u8) { *__self == *o } }
// --- case ---
//~ ERROR R-Override @10
fn Same__u8__twice[Same: Same<u8> row {diverge}](a: &u8, n: usize) -> Bool requires 1 <= n { true }
canon Same<u8> = Same__u8 { Same__twice = Same__u8__twice };
fn main() -> Int { 0 }
