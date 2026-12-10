struct S: forget copy { b: Bytes[4], k: u8 }
struct H: forget { s: S, n: u8 }
fn main() -> u8 {
    let h = H { s: S { b: bytes_new(4), k: 1u8 }, n: 2u8 };
    let p = slice_mut(&mut h.s.b, 0usize, 2usize);
    let g = h;
    let w = &g;
    byte_put(p, 0usize, 7u8);
    let t = (*w).s;
    byte_at(&t.b, 0usize)
}
