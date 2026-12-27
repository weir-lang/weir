// corpus.md §5.S.6 R-array-overwritten-before-a-callee-reads-it ❌ R-Spawn: a callee writes an array whole through a handle and then reads its view of it, which native code takes for storage nothing else writes: the view is of the elements the store put there (decision 16652)
//~ ERROR R-Spawn @9
//~ UNCHECKED violation noalias
struct A: forget { t: Array[2] u8 }
fn f(v: &Slice u8, h: Ref[_] A) -> u8 { h.t = [3u8, 4u8]; if 0usize < bytes_len(v) { byte_at(v, 0usize) } else { 0u8 } }
fn main[al: Alloc]() -> u8 {
    let s = arena[al]();
    let h = alloc_ref(s, A { t: [1u8, 2u8] });
    f(array_view(&h.t), h)
}
