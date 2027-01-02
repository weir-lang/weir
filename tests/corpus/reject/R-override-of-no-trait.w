// corpus.md §5.W.17 R-override-of-no-trait ❌ R-Override: a declaration names, for a function generic in no canonical trait, one to run for it

// `Same__twice` takes no `Same<Self_>`, so nothing says that a caller's type has the declaration (clause 2).
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
fn Same__twice<Self_>(a: &Self_, b: &Self_) -> Bool { true }
handler Same__u8 for Same<u8> shared { tail same(__self: &u8, o: &u8) { *__self == *o } }
// --- case ---
//~ ERROR R-Override @10
fn Same__u8__twice(a: &u8, b: &u8) -> Bool { true }
canon Same<u8> = Same__u8 { Same__twice = Same__u8__twice };
fn main() -> Int { 0 }
