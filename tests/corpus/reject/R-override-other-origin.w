// corpus.md §5.W.17 R-override-other-origin ❌ R-Override: a function that runs for another hands out a borrow of another argument than the other declares

// `Same__twice`'s result borrows `a`, so its caller may end `b` while it lives (clause 3).
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
fn Same__twice<Self_>[Same: Same<Self_> row {diverge}](a: &Int, b: &Int, s: &Self_) -> &{a} Int { if Same.same(s, s) { a } else { a } }
handler Same__u8 for Same<u8> shared { tail same(__self: &u8, o: &u8) { *__self == *o } }
// --- case ---
//~ ERROR R-Override @10
fn Same__u8__twice[Same: Same<u8> row {diverge}](a: &Int, b: &Int, s: &u8) -> &{b} Int { b }
canon Same<u8> = Same__u8 { Same__twice = Same__u8__twice };
fn main() -> Int { 0 }
