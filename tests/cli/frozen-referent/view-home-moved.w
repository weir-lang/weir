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
