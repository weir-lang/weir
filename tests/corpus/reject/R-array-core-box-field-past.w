// corpus.md §5.W.25 R-array-core-box-field-past ❌ R-EntryFact: through a box the length is still `n`, so a literal index `n` fails the proved form's `i < a.len`
// Unchecked, the element read past the end fires `fact`.
//~ ERROR R-EntryFact @8
//~ UNCHECKED violation fact
struct W: forget { xs: Array[4] Int, tag: Int }
fn main[a: Alloc, f: Free]() -> Int {
    let b = new[a] W { xs: [1, 2, 3, 4], tag: 9 };
    let t = array_get(&b.xs, 4usize);
    destroy[f] b;
    t
}
