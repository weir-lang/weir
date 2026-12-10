fn main() -> i32 {
    let arr = [1i32, 2i32];
    let v = array_view_mut(&mut arr);
    let w = array_ref(&arr, 0usize);
    simd_store(v, 0usize, simd_splat<Simd[2] i32>(7i32));
    *w
}
