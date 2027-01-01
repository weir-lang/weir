// corpus.md §5.W.4 R-buf-field-write-handler-state ❌ R-UnsafeScope
// As R-buf-field-write, with the `Buf` in handler state: safe code writing `self.v.len` is R-UnsafeScope; run unchecked, `peek`'s `buf_get` reads past the allocation (decision 460; hole, found by review).
//~ ERROR R-UnsafeScope @9
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get};
fn peek<r: region>(v: &Buf<Int>[r]) -> Int { if 50usize < v.len { buf_get<Int>(v, 50usize) } else { 0 } }
effect E { tail op poke() -> Int; }
handler H<r: region>[f: Free[r]](mut v: Buf<Int>[r]) for E {
    tail poke() { self.v.len = 100usize; peek(&self.v) }
    finally { let v = self.v; destroy[f] v }
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut v, 10);
    with h = H[f](v) { h.poke() }
}
