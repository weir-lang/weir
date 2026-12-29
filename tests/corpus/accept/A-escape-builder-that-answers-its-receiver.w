// corpus.md §5.K A-escape-builder-that-answers-its-receiver ✅ a push through `s.out` changes the elements of `b`, and `s`, which `put` answers, holds no borrow of one: a chain of calls goes on
//~ OUTCOME value 7
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push};
struct Bl: forget { out: &mut Buf<Int>, sep: &Int }
fn put[al: Alloc](s: &mut Bl, x: Int) -> &mut Bl { buf_push<Int>[al](s.out, x); buf_push<Int>[al](s.out, *s.sep); s }
fn main[al: Alloc, fr: Free]() -> Int {
    let b = buf_new<Int>[al]();
    let z = 7;
    let s = Bl { out: &mut b, sep: &z };
    put[al](put[al](put[al](&mut s, 1), 2), 3);
    let n = b.len;
    destroy[fr] b;
    if n == 6usize { z } else { 0 }
}
