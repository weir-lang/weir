// corpus.md §5.K.204 R-frozen-box-home-unboxed-read-old ❌ R-Escape: a byte stored through a span of a boxed struct's `b.s.b` after `unbox` took the struct out to `old`, under a shared borrow of `old`, then `*w` reborrowed; the store stamps the struct that still holds the byte array, wherever it now lives
// Unchecked, the span's home `b.s.b` (rooted at the box's object) is gone, so the store stamps the objects on the recorded way that still hold the array, from the innermost out (`M::home`, `Home::held`; decision 7101), and the walk of `*w` meets `S` written after `w` was taken: frozen-referent.
//~ ERROR R-Escape @12
//~ UNCHECKED violation frozen-referent
struct S: forget { b: Array[4] u8, k: u8 }
struct H: forget { s: S, n: u8 }
fn main[al: Alloc, fr: Free]() -> u8 {
    let b = new[al] H { s: S { b: array_repeat(0u8, 4), k: 1u8 }, n: 2u8 };
    let p = slice_mut(array_view_mut(&mut b.s.b), 0usize, 2usize);
    let old = unbox[fr](b);
    let w = &old.s;
    byte_put(p, 0usize, 7u8);
    let r = &*w;
    (*r).k
}
