// corpus.md §5.W.17 R-override-calls-itself ❌ R-Residual × R-NoAmbient: a function that runs for another calls it at its own type, which runs it again, so the other may diverge

// The body of `Same__twice` ends at once, but at `u8` it is `Same__u8__twice`, which calls it: the divergence graph has the edge between them (R-Override clause 6), so a caller within `realtime` is refused.
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {} terminates; }
fn Same__twice<Self_>[Same: Same<Self_> row {}](a: &Self_, b: &Self_) -> Bool { true }
handler Same__u8 for Same<u8> shared { tail same(__self: &u8, o: &u8) { *__self == *o } }
// --- case ---
//~ ERROR R-Residual @12
fn Same__u8__twice[Same: Same<u8> row {}](a: &u8, b: &u8) -> Bool { with h = canon Same<u8> { Same__twice<u8>[h](a, b) } }
canon Same<u8> = Same__u8 { Same__twice = Same__u8__twice };
fn soon(a: &u8) -> Bool within realtime { with h = canon Same<u8> { Same__twice<u8>[h](a, a) } }
fn main() -> Bool { soon(&1u8) }
