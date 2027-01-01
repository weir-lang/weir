// corpus.md §5.S.2 R-escape-self-loan-buf-push ❌ R-Escape: a nested field borrowing a sibling (`s.i.b = &s.a`) and `s` pushed into a `Buf` (decision 10790)
// The push moves `s`, which depends on itself through the loan of `s.a` its field holds (R-Store clause 1); the `Buf` gains `s`'s origins at the call (R-Store clause 4), so reading the element through it uses the moved `s` (R-Escape clause 9). Rust refuses the move (E0505). Unchecked, object-liveness reports the read.
//~ ERROR R-Escape @15
//~ ERROR R-Escape @16
//~ ERROR R-Escape @17
//~ UNCHECKED violation object-liveness
use std::buf::{Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct I: forget { b: &Int }
struct S: forget { a: Int, i: I }
fn main[al: Alloc, f: Free]() -> Int {
    let x = 0;
    let s = S { a: 41, i: I { b: &x } };
    s.i.b = &s.a;
    let v = buf_new<S>[al]();
    buf_push<S>[al](&mut v, s);
    let r = if 0usize < v.len { let e = buf_ref<S>(&v, 0usize); *(*e).i.b } else { 0 };
    destroy[f] v;
    r
}
