// corpus.md §5.L.4 A-loan-field-elements-written ✅ R-loan-field-elements-written's neighbour: a borrow of one field, plain or a buffer, stands while an element of another is written
//~ OUTCOME value 16
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut as buf_mut};
struct C: destruct { b: Buf<Int>, d: Buf<Int>, k: Int }
fn one[a: Alloc](n: Int) -> Buf<Int> { let b: Buf<Int> = buf_new<Int>[a](); buf_push<Int>[a](&mut b, n); b }

fn plain(c: &mut C) -> Int {
    let q = &(*c).k;
    if 0usize < (*c).b.len { let p = buf_mut<Int>(&mut (*c).b, 0usize); *p = 9 } else { () };
    *q
}
fn other(c: &mut C) -> Int {
    let q = &(*c).d;
    if 0usize < (*c).b.len { let p = buf_mut<Int>(&mut (*c).b, 0usize); *p = 9 } else { () };
    if 0usize < q.len { buf_get<Int>(q, 0usize) } else { 0 }
}
fn main[a: Alloc, f: Free]() -> Int {
    let c = C { b: one[a](1), d: one[a](2), k: 5 };
    let n = plain(&mut c) +% other(&mut c);
    if 0usize < c.b.len { n = n +% buf_get<Int>(&c.b, 0usize) } else { () };
    destroy[f] c;
    n
}
