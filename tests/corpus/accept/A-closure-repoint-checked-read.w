// corpus.md §5.K.34 A-closure-repoint-checked-read ✅ W-ClosureBorrow clause 8: a read guarded by a fact of `v`, past a write through a capture re-pointed to `v`, keeps its bounds check
// No fact names `v` in the body, so the check stays and halts. With the fact kept, native code dropped the check and read past the buffer (decision 15834).
//~ OUTCOME halt "index out of bounds: the len is 8 but the index is 90"
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::as_slice as buf_slice};
fn ap(f: fn() -> Int) -> Int { f() }
fn ones[al: Alloc](n: Int) -> Buf<u8> {
    let b = buf_new<u8>[al]();
    for i in 0..n { buf_push<u8>[al](&mut b, 1u8) };
    b
}
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int {
    let b = ones[al](8);
    let x = {
        let xs = buf_slice<u8>(&b);
        let v = 2usize; let a = 2usize;
        let r = &mut a;
        let f = || -> Int { if v < xs.len { *r = 90usize; wrap<u8, Int>(byte_at[pn](xs, v)) } else { 0 } };
        r = &mut v;
        ap(f)
    };
    destroy[fr] b;
    x
}
