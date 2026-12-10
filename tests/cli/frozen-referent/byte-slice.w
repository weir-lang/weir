fn main() -> u8 {
    let b = bytes_new(4);
    let s = slice_mut(&mut b, 0usize, 2usize);
    let w = &b;
    byte_set(s, 0usize, 7u8);
    byte_at(w, 0usize)
}
