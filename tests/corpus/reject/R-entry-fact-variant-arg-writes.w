// corpus.md §5.W.3 R-entry-fact-variant-arg-writes ❌ R-EntryFact: a variant literal argument holding a call that writes the field the entry fact names is not inert
// `At(shrink(&mut v))` runs `shrink`, whose footprint is `{len}`: the literal is as inert as its values, so the arguments are not inert and the `i < v.len` tested before is not `get`'s (decision 827). Run unchecked, `get` is entered with `v.len` = 0.
//~ ERROR R-EntryFact @12
//~ UNCHECKED violation fact
struct V: forget { len: usize }
enum Hint<T>: forget { No, At(T) }
fn shrink(v: &mut V) -> usize { v.len = 0usize; 0usize }
fn get(h: Hint<usize>, v: &V, i: usize) -> usize requires i < v.len { i }
fn main() -> usize {
    let v = V { len: 4usize };
    let i = 2usize;
    if i < v.len { get(At<usize>(shrink(&mut v)), &v, i) } else { 0usize }
}
