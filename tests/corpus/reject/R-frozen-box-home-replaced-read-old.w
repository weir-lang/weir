// corpus.md §5.K.204 R-frozen-box-home-replaced-read-old ❌ R-Loan: a byte stored through a span of a boxed struct's `b.s.b` after `replace` took `b.s` out to `old`, under a shared borrow of `old`, then `*w` reborrowed
// `replace(&mut b.s, …)` ends `p`'s loan of `b.s.b` (R-Loan clause 15), so the store through `p` is R-Loan. Unchecked, the span is of the storage of `b.s.b`, which now holds the new array: the store lands there and `old` keeps its own, so the run is clean (decision 16652). R-frozen-box-home-unboxed-read-old holds what this case held of a home whose holder moved.
//~ ERROR R-Loan @11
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
