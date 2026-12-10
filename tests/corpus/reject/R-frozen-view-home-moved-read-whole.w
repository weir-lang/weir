// corpus.md §5.S.2 R-frozen-view-home-moved-read-whole ❌ R-Escape: R-frozen-home-moved-read-whole with a vector stored through an array's mutable view: the store finds the view's home gone and stamps the objects that still hold the array in place
// As R-frozen-home-moved-read-whole: the store through `v` stamps the element at `g`'s `H` through `s` and `a` (`stamp_write` of a view slot at `M::home`; decision 7101), which the copy of `(*w).s` meets. Before 7101 it stamped the array alone and the copy read 9.
//~ ERROR R-Escape @12
//~ UNCHECKED violation frozen-referent
struct S: forget copy { a: Array[2] i32, k: i32 }
struct H: forget { s: S, n: i32 }
fn main() -> i32 {
    let h = H { s: S { a: [3i32, 4i32], k: 1i32 }, n: 2i32 };
    let v = array_view_mut(&mut h.s.a);
    let g = h;
    let w = &g;
    simd_store(v, 0usize, simd_splat<Simd[2] i32>(9i32));
    let t = (*w).s;
    array_get(&t.a, 0usize)
}
