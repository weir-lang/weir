// corpus.md §5.W.17 R-override-fixed-region ❌ R-Override: a function that runs for another fixes the region of `Self`, where a caller's is any

// `Same__Box__twice` reads its `_` as one region, the one an `Alloc` of its row would serve too; the caller's box lies in any (clause 3).
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
fn Same__twice<Self_>[Same: Same<Self_> row {diverge}](a: &Self_, b: &Self_) -> Bool { event("trait"); if Same.same(a, b) { Same.same(b, a) } else { false } }
handler Same__u8 for Same<u8> shared { tail same(__self: &u8, o: &u8) { *__self == *o } }
// --- case ---
//~ ERROR R-Override @11
handler Same__Box<s: region> for Same<Box[s] Int> shared { tail same(__self: &Box[s] Int, o: &Box[s] Int) { **__self == **o } }
fn Same__Box__twice[Same: Same<Box[_] Int> row {diverge}](a: &Box[_] Int, b: &Box[_] Int) -> Bool { **a == **b }
canon Same<Box[_] Int> = Same__Box { Same__twice = Same__Box__twice };
fn Same__u8__twice[Same: Same<u8> row {diverge}](a: &u8, b: &u8) -> Bool { true }
canon Same<u8> = Same__u8 { Same__twice = Same__u8__twice };
fn main() -> Int { 0 }
