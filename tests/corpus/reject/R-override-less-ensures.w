// corpus.md §5.W.17 R-override-less-ensures ❌ R-Override: a function that runs for another does not ensure what the other tells its callers

// A caller of `Same__twice` indexes by its result, `result <= n` (clause 4).
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
fn Same__twice<Self_>[Same: Same<Self_> row {diverge}](a: &Self_, n: usize) -> usize ensures result <= n { if Same.same(a, a) { n } else { 0usize } }
handler Same__u8 for Same<u8> shared { tail same(__self: &u8, o: &u8) { *__self == *o } }
// --- case ---
//~ ERROR R-Override @10
fn Same__u8__twice[Same: Same<u8> row {diverge}](a: &u8, n: usize) -> usize { 7usize }
canon Same<u8> = Same__u8 { Same__twice = Same__u8__twice };
fn main() -> Int { 0 }
