// corpus.md §5.Z.1 A-bytes-copy-elements ✅ R-Array: a `Array[n] u8` is a `copy` element: `array_repeat` copies it into each element and `array_get` copies one out (R-Array), and `gen_get` copies it out of a pool node (R-GenCheck clause 5) (decision 4865)
// Element 0 of `a` is written through `m` (1); elements 2 and 0 are copied out (4, 1); the node `g` holds a copy of `k`, read out twice (4, 4). Value `4 + 10 + 400 + 4000` → 4414.
//~ OUTCOME value 4414
fn main[al: Alloc, pa: Panic]() -> Int {
    let k: Array[2] u8 = array_repeat(0u8, 2);
    byte_set(array_view_mut(&mut k), 1usize, 4u8);
    let a = array_repeat(k, 3usize);
    let m = array_mut(&mut a, 0usize);
    byte_set(array_view_mut(m), 1usize, 1u8);
    let e = array_get(&a, 2usize);
    let f = array_get(&a, 0usize);
    let p = pool[al]();
    let g = gen_new(p, k);
    let c: Array[2] u8 = gen_get[pa](g);
    let d: Array[2] u8 = gen_get[pa](g);
    let v = from<u8, Int>(byte_at(array_view(&e), 1usize)) +% from<u8, Int>(byte_at(array_view(&f), 1usize)) *% 10 +% from<u8, Int>(byte_at(array_view(&c), 1usize)) *% 100 +% from<u8, Int>(byte_at(array_view(&d), 1usize)) *% 1000;
    destroy p;
    v
}
