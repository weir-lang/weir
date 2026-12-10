// corpus.md §5.W.16 R-const-bytes-view-local ❌ R-Escape: a `&Bytes` `const` viewing a local of its initialiser (decision 8931)
// A frozen `&Bytes` is a static view (W-Const clause 5), so its initialiser's value borrows nothing: `V` views the buffer `b`, which ends with the initialiser, and is R-Escape there, as a function returning such a view would be. Static only: a run without the checker computes no `const`.
// --- shared setup ---
fn view(b: &Bytes) -> &Bytes { b }
// --- case ---
//~ ERROR R-Escape @7
const V: &Bytes = { let b = bytes_new(4usize); view(&b) };
fn main() -> Int { 1 }
