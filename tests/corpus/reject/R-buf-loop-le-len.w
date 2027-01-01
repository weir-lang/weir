// corpus.md §5.W.4 R-buf-loop-le-len ❌ R-EntryFact
// The loop bound `i <= v.len` admits `i = v.len`, which `buf_get`'s `i < v.len` refuses; unchecked, the last read enters `buf_get` with the fact false.
//~ ERROR R-EntryFact @13
//~ UNCHECKED violation fact
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get};
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](2usize);
    buf_push<Int>[a](&mut v, 10);
    buf_push<Int>[a](&mut v, 20);
    let i = 0usize;
    let s = 0;
    loop {
        if i <= v.len { s = s +% buf_get<Int>(&v, i); i = i +% 1usize; } else { break (); }
    };
    destroy[f] v;
    s
}
