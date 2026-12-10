// corpus.md §5.S.2 A-frozen-home-moved-written-before-borrow ✅ value 7: R-frozen-home-moved-read-whole with the shared borrow of `g` taken after the store; the store stamps the objects that hold the `Bytes` now, before the borrow
// The store through `p` stamps `g`'s `H` through `s` and `b` (decision 7101) before `w = &g` takes its stamp, so the copy of `(*w).s` meets no write after `w`; it reads the stored byte.
//~ OUTCOME value 7
struct S: forget copy { b: Bytes[4], k: u8 }
struct H: forget { s: S, n: u8 }
fn main() -> u8 {
    let h = H { s: S { b: bytes_new(4), k: 1u8 }, n: 2u8 };
    let g = h;
    let p = slice_mut(&mut g.s.b, 0usize, 2usize);
    byte_put(p, 0usize, 7u8);
    let w = &g;
    let t = (*w).s;
    byte_at(&t.b, 0usize)
}
