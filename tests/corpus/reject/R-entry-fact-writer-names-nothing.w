// corpus.md §5.W.3 R-entry-fact-writer-names-nothing ❌ R-EntryFact: the last argument whose evaluation writes stands for no term, not even the result its callee's `ensures` bounds, so `below(set(&mut j))` is refused where `let t = set(&mut j); below(t)` is not, and a proved built-in's operand alike (decision 12440)
// Static only: `set` returns 0, so no run breaks `i < 3`, `i < a.len` or `k < 4`. A built-in's operand before its writing index stands for nothing either (`a.len`).
//~ ERROR R-EntryFact @12
//~ ERROR R-EntryFact @13
//~ ERROR R-EntryFact @14
fn set(p: &mut usize) -> usize ensures result < 3 { *p = 9usize; 0usize }
fn below(i: usize) -> usize requires i < 3 { i }
fn main() -> usize {
    let j = 1usize;
    let a = [1u32, 2u32, 3u32];
    let t = set(&mut j);
    let x = below(set(&mut j));
    let y = array_get(&a, set(&mut j));
    let z = simd_lane(simd_splat<Simd[4] u32>(1u32), set(&mut j));
    below(t) +% x +% from<u32, usize>(y +% z)
}
