// corpus.md §5.S.2 R-frozen-home-moved-read-whole ❌ R-Escape: a byte stored through a span of `h.s.b` after `h` moved to `g` under a shared borrow of `g`, then `(*w).s` copied whole; the store finds the span's home gone and stamps the objects that still hold the byte array in place
// `slice_mut(&mut h.s.b, …)` borrows `h`, which `let g = h` moves while `p` is live, so the store through `p` is R-Escape. Unchecked, the span's home `h.s.b` no longer holds its byte array, so the store stamps the outermost object on the recorded way that still holds it, `g`'s `H`, through `s` and `b` (`M::home`, `Home::held`; decision 7101), and the copy of `(*w).s` meets `H`'s field `s` written after `w` was taken: frozen-referent. Before 7101 the store stamped the byte array alone and the copy read 7.
//~ ERROR R-Escape @12
//~ UNCHECKED violation frozen-referent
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
