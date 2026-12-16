// corpus.md §5.K.204 R-frozen-box-home-replaced-read-old ❌ R-Loan: a byte stored through a span of a boxed struct's `b.s.b` after `replace` took `b.s` out to `old`, under a shared borrow of `old`, then `*w` reborrowed; the store stamps the struct that still holds the byte array, wherever it now lives
// `replace(&mut b.s, …)` ends `p`'s loan of `b.s.b` (R-Loan clause 15), so the store through `p` is R-Loan. Unchecked, the span's home `b.s.b` (rooted at the box's object) now holds the new byte array, so the store stamps the objects on the recorded way that still hold the stored one, from the innermost out: `old`'s `S` alone, since the box's `H` holds the new `S` (`M::home`, `Home::held`; decision 7101), and the walk of `*w` meets `S` written after `w` was taken: frozen-referent. Kills `src/interp/place.rs:1126:13: delete match arm Root::Obj(x) in M::set_home` (no holder recorded for a home in a box: the store stamped the byte array alone) and `src/interp/place.rs:1162:46: replace match guard *y == next with true in M::home` (the walk went on past `H`, which no longer holds `old`'s `S`, and stamped the new `S` in `b`) (decision 7104): under either, `outcome value 1`.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct S: forget { b: Array[4] u8, k: u8 }
struct H: forget { s: S, n: u8 }
fn main[al: Alloc]() -> u8 {
    let b = new[al] H { s: S { b: array_repeat(0u8, 4), k: 1u8 }, n: 2u8 };
    let p = slice_mut(array_view_mut(&mut b.s.b), 0usize, 2usize);
    let old = replace(&mut b.s, S { b: array_repeat(0u8, 4), k: 3u8 });
    let w = &old;
    byte_put(p, 0usize, 7u8);
    let r = &*w;
    let k = (*r).k;
    destroy b;
    k
}
