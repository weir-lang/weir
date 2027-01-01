// corpus.md §5.L.4 R-loan-field-elements-written ❌ R-Loan clause 28: a borrow of a field, or a slice of what it holds kept in a loop, ends where an element of the field is written: the elements lie at the field's path
//~ ERROR R-Loan @14
//~ ERROR R-Loan @19
//~ ERROR R-Loan @24
//~ UNCHECKED violation frozen-referent
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut as buf_mut, Buf::as_slice as buf_slice, Buf::as_mut_slice as buf_slice_mut};
use std::slice::{index_ref as idx, index_mut as idx_mut};
struct C: destruct { b: Buf<Int>, d: Buf<Int>, k: Int }
fn one[a: Alloc](n: Int) -> Buf<Int> { let b: Buf<Int> = buf_new<Int>[a](); buf_push<Int>[a](&mut b, n); b }

fn elem(c: &mut C) -> Int {
    let q = &(*c).b;
    if 0usize < (*c).b.len { let p = buf_mut<Int>(&mut (*c).b, 0usize); *p = 9 } else { () };
    if 0usize < q.len { buf_get<Int>(q, 0usize) } else { 0 }
}
fn ranged(c: &mut C) -> Int {
    let q = &(*c).b;
    let s = buf_slice_mut<Int>(&mut (*c).b);
    if 0usize < s.len { let p = idx_mut<Int>(s, 0usize); *p = 9 } else { () }; if 0usize < q.len { buf_get<Int>(q, 0usize) } else { 0 }
}
fn kept(c: &mut C) -> Int {
    let r = buf_slice<Int>(&(*c).d);
    for i in 0..2 { r = buf_slice<Int>(&(*c).b) };
    if 0usize < (*c).b.len { let p = buf_mut<Int>(&mut (*c).b, 0usize); *p = 9 } else { () }; if 0usize < r.len { let e = idx<Int>(r, 0usize); *e } else { 0 }
}
fn main[a: Alloc, f: Free]() -> Int {
    let c = C { b: one[a](1), d: one[a](2), k: 0 };
    let n = kept(&mut c) +% elem(&mut c) +% ranged(&mut c);
    destroy[f] c;
    n
}
