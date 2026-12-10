// corpus.md §5.W.3 R-entry-inert-footprint-writes ❌ R-EntryFact, R-Loan: an argument calls a function whose footprint writes the field the entry fact names
// `shrink`'s footprint is `{len}`, so evaluating its call may change `v.len`: the arguments are not inert, and the `i < v.len` tested before is not `get`'s `i < v.len`. Run unchecked, `get` is entered with `v.len` = 0.
//~ ERROR R-EntryFact @12
//~ ERROR R-Loan @12
//~ UNCHECKED violation fact
struct V: forget { len: usize }
fn shrink(v: &mut V) -> usize { v.len = 0usize; 0usize }
fn get(v: &V, i: usize, k: usize) -> usize requires i < v.len { i +% k }
fn main() -> usize {
    let v = V { len: 4usize };
    let i = 2usize;
    if i < v.len { get(&v, i, shrink(&mut v)) } else { 0usize }
}
//| fn shrink(v: &mut V) -> usize { v.len = 0usize; 0usize }
//| if i < v.len { get(&v, i, shrink(&mut v)) } else { 0usize }
