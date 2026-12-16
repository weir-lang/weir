struct S: forget copy { b: Array[4] u8, k: u8 }
struct H: forget { s: S, n: u8 }
fn main() -> u8 {
    let h = H { s: S { b: array_repeat(0u8, 4), k: 1u8 }, n: 2u8 };
    let p = slice_mut(array_view_mut(&mut h.s.b), 0usize, 2usize);
    let g = h;
    let w = &g;
    byte_put(p, 0usize, 7u8);
    let t = (*w).s;
    byte_at(array_view(&t.b), 0usize)
}
