struct S: forget copy { a: Array[2] i32, k: i32 }
fn main() -> i32 {
    let s = S { a: [1i32, 2i32], k: 3i32 };
    let v = array_view_mut(&mut s.a);
    let w = &s;
    simd_store(v, 0usize, simd_splat<Simd[2] i32>(7i32));
    let t = *w;
    t.k
}
