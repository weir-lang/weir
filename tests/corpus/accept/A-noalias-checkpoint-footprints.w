// corpus.md §5.S.6 A-noalias-checkpoint-footprints ✅ value 3: a search takes a checkpoint while four marked activations are live, of a field two steps down, an array of 48 nested structs, an array written whole through a callee and a byte span (decision 7977)
// A checkpoint counts the monitor's state (`M::bytes`, `Na::bytes`) with each footprint computed: a slot, 97 objects, 16 locations seen, a span with no slot. The estimate only decides which checkpoints a search keeps, but in the `gate` build an estimate that subtracts or divides where it should add or multiply panics on overflow or zero here: kills those `Na::bytes` mutants (decision 7977).
struct W: forget copy { p: Int, q: Int }
struct V: forget copy { w: W, r: Int }
fn spin(n: usize) -> Unit { for i in 0usize..n { } }
fn fill(r: &mut Array[16] Int) -> Unit { for i in 0usize..16usize { let old = array_replace(r, i, 1); } }
fn g(a: &mut Int, t: &mut Array[48] V, r: &mut Array[16] Int, sp: &mut Slice u8) -> Int {
    fill(r);
    spin(300usize);
    let x = if coin() { 1 } else { 0 };
    spin(300usize);
    *a = x;
    *a +% array_get(&*r, 3usize) +% array_get(&*t, 5usize).r
}
fn main[p: Panic]() -> Int {
    let s = V { w: W { p: 0, q: 0 }, r: 0 };
    let vs: Array[48] V = array_repeat(V { w: W { p: 0, q: 0 }, r: 2 }, 48usize);
    let arr: Array[16] Int = array_repeat(0, 16usize);
    let k: Array[4] u8 = array_repeat(0u8, 4);
    g(&mut s.w.p, &mut vs, &mut arr, slice_mut[p](array_view_mut(&mut k), 1usize, 3usize))
}
