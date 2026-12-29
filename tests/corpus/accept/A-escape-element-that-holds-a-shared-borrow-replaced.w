// corpus.md §5.K A-escape-element-that-holds-a-shared-borrow-replaced ✅ `replace` changes `*e`, an `Option<&Int>`: nothing is written past a shared borrow, so `s`, which `e` came out of, stays
//~ OUTCOME value 5
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn at(s: &mut Slice Option<&Int>, i: usize) -> &mut {s[i]} Option<&Int> requires i < s.len { unsafe { ptr_mut(ptr_offset(slice_ptr(&*s), i)) } }
fn put(e: &mut Option<&Int>, x: &Int) -> Unit { let o = replace(e, Some<&Int>(x)); }
fn main[al: Alloc, fr: Free]() -> Int {
    let x = 1;
    let y = 5;
    let b = buf_new<Option<&Int>>[al]();
    buf_push<Option<&Int>>[al](&mut b, Some<&Int>(&x));
    buf_push<Option<&Int>>[al](&mut b, None<&Int>());
    { let s = buf_slice_mut<Option<&Int>>(&mut b, 0usize, b.len); for i in 0usize..s.len { let e = at(&mut *s, i); put(e, &y) } };
    destroy[fr] b;
    y
}
