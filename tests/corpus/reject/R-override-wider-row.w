// corpus.md §5.W.17 R-override-wider-row ❌ R-Override: a function that runs for another takes a capability it does not: a caller supplies what the other declares

// `p` is no capability of `Same__twice`'s, so no call of it brings one (clause 3).
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
fn Same__twice<Self_>[Same: Same<Self_> row {diverge}](a: &Self_, b: &Self_) -> Bool { event("trait"); if Same.same(a, b) { Same.same(b, a) } else { false } }
handler Same__u8 for Same<u8> shared { tail same(__self: &u8, o: &u8) { *__self == *o } }
// --- case ---
//~ ERROR R-Override @10
fn Same__u8__twice[Same: Same<u8> row {diverge}, p: Panic](a: &u8, b: &u8) -> Bool { p.panic("no") }
canon Same<u8> = Same__u8 { Same__twice = Same__u8__twice };
fn main() -> Int { 0 }
