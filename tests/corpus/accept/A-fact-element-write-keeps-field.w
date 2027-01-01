// corpus.md §5.K.33 A-fact-element-write-keeps-field ✅ R-EntryFact: a write into element storage keeps a fact on a field read through another borrow
// (kills `src/check/facts.rs:953:9: replace Checker<'p>::in_elements -> bool with false`) `*m = 25` writes through `m`, whose origins are all element nodes of `b`, so it forgets only terms read through element borrows; `i < r.len` survives for `get`'s `i < v.len` (R-Disjoint). Value 2.
//~ OUTCOME value 2
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut as buf_mut};
struct V: forget { len: usize }
fn get(v: &V, i: usize) -> usize requires i < v.len { i }
fn main[a: Alloc, f: Free]() -> usize {
    let s = V { len: 4usize };
    let r = &s;
    let b = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut b, 10);
    let i = 2usize;
    let out = if 0usize < b.len {
        let m = buf_mut<Int>(&mut b, 0usize);
        if i < r.len {
            *m = 25;
            get(r, i)
        } else { 0usize }
    } else { 0usize };
    destroy[f] b;
    out
}
