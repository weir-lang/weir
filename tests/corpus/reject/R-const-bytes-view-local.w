// corpus.md §5.W.16 R-const-bytes-view-local ❌ R-Escape: a `&Slice u8` `const` viewing a local of its initialiser (decision 8931)
// A frozen `&Slice u8` is a static view (W-Const clause 5), so its initialiser's value borrows nothing: `V` views the buffer `b`, which ends with the initialiser, and is R-Escape there, as a function returning such a view would be. Static only: a run without the checker computes no `const`.
// --- shared setup ---
fn view(b: &Slice u8) -> &Slice u8 { b }
// --- case ---
//~ ERROR R-Escape @7
const V: &Slice u8 = { let b = array_repeat(0u8, 4usize); view(array_view(&b)) };
fn main() -> Int { 1 }
