// corpus.md §5.W.4 A-buf-handler-state-other-field ✅ R-UnsafeScope
// Handler state beside a `Buf` may be written in safe code: only the `Buf`'s own fields carry its raw pointer's invariant.
//~ OUTCOME value 7
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get};
fn peek<r: region>(v: &Buf<Int>[r]) -> Int { if 50usize < v.len { buf_get<Int>(v, 50usize) } else { 0 } }
effect E { tail op poke() -> Int; }
handler H<r: region>[f: Free[r]](v: Buf<Int>[r], mut n: Int) for E {
    tail poke() { self.n = 7; peek(&self.v) +% self.n }
    finally { let v = self.v; destroy[f] v }
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut v, 10);
    with h = H[f](v, 0) { h.poke() }
}
