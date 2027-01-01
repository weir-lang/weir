// corpus.md §5.W.4 A-buf-push-get-sum ✅ R-EntryFact
// The prelude's `Buf`: pushes past capacity grow it, `buf_replace` and `buf_get` under `i < v.len` need no check, `buf_pop` moves the last element out, `buf_get_checked` bounds-checks with `Panic`.
//~ OUTCOME value 69
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index as buf_get, Buf::index_checked as buf_get_checked, Buf::replace_at as buf_replace};
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut v, 10);
    buf_push<Int>[a](&mut v, 20);
    buf_push<Int>[a](&mut v, 12);
    let old = if 1usize < v.len { buf_replace<Int>(&mut v, 1usize, 5) } else { 0 };
    let s = old;
    let i = 0usize;
    loop {
        if i < v.len { s = s +% buf_get<Int>(&v, i); i = add_proved(i, 1usize); } else { break (); }
    };
    let last = match buf_pop<Int>(&mut v) { Some(x) => x, None => 0 };
    let t = s +% last +% buf_get_checked<Int>[p](&v, 0usize);
    destroy[f] v;
    t
}
