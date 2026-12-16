fn main() -> u8 {
    let b = array_repeat(0u8, 4);
    let s = slice_mut(array_view_mut(&mut b), 0usize, 2usize);
    let w = &b;
    byte_set(s, 0usize, 7u8);
    byte_at(array_view(w), 0usize)
}
