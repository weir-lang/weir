fn main[p: Panic]() -> i32 {
    let a = [1i32, 2i32];
    let v = array_view(&a);
    let m = array_mut(&mut a, 0usize);
    *m = 9i32;
    let w = simd_load<Simd[2] i32>[p](v, 0usize);
    simd_lane(w, 0usize)
}
