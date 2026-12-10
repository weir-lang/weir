fn main() -> u32 {
    let b = bytes_new(4);
    let m = &mut b;
    let w = &b;
    store_le<u32>(m, 0usize, 7u32);
    load_le<u32>(w, 0usize)
}
