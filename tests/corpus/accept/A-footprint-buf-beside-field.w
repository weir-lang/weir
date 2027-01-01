// corpus.md §5.W.5 A-footprint-buf-beside-field ✅ R-Footprint: a write to a field beside a `Buf` keeps borrows of its elements
// `bump` writes `s.n`, an `Int` beside the raw-holding `s.v`, so it changes no shape behind `s` (footprint `{n}`, without `and its shape`), and `e` survives the call.
//~ OUTCOME value 13
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct S: destruct { v: Buf<Int>, n: Int }
fn bump(s: &mut S) -> Unit { s.n = s.n +% 1; }
fn main[a: Alloc, f: Free]() -> Int {
    let s = S { v: buf_with_capacity<Int>[a](1usize), n: 2 };
    buf_push<Int>[a](&mut s.v, 10);
    let r = if 0usize < s.v.len {
        let e = buf_ref<Int>(&s.v, 0usize);
        bump(&mut s);
        *e +% s.n
    } else { 0 };
    destroy s;
    r
}
