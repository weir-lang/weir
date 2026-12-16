fn main() -> u32 {
    let b = array_repeat(0u8, 4);
    let m = &mut b;
    let w = &b;
    store_le<u32>(array_view_mut(m), 0usize, 7u32);
    load_le<u32>(array_view(w), 0usize)
}
