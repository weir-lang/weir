// Arrays of arrays natively (`arrays.rs`): an element that is itself in memory is copied out,
// replaced and returned by value as a block; a borrowed row is read through; a `u8` array's view
// is a `&Bytes` through `slice_bytes`.
fn pick(m: &Array[2] Array[3] i32, i: usize) -> Array[3] i32 {
    if i < 2usize { array_get(m, i) } else { array_repeat(0i32, 3usize) }
}
fn bytes_of() -> Array[2] u8 { [1u8, 2u8] }
fn main[p: Panic]() -> Int {
    let mm = [[1i32, 2i32, 3i32], [4i32, 5i32, 6i32]];
    let row = array_ref(&mm, 1usize);
    let a = array_get(row, 2usize);
    let r0 = pick(&mm, 0usize);
    let old = array_replace[p](&mut mm, 0usize, [7i32, 8i32, 9i32]);
    let r1 = pick(&mm, 0usize);
    let b = array_get(&old, 1usize) +% array_get(&r0, 2usize) +% array_get(&r1, 0usize);
    let bb = bytes_of();
    let bs = slice_bytes(array_view(&bb));
    from<i32, Int>(a +% b) +% from<u8, Int>(byte_at[p](bs, 1usize))
}
