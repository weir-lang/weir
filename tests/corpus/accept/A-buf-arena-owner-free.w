// corpus.md §5.W.4 A-buf-arena-owner-free ✅ R-DropRow
// The glue of a `Buf` homed in an arena takes its `Free[home]` from the arena's owner: destroying it, and a struct holding one, inside `with a` resolves `a`'s `free`, not the root's heap `Free`, which still serves a heap `Buf` (decision 552).
//~ OUTCOME value 0
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct W: destruct { b: Buf<u8>[home] }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a {
        let v = buf_with_capacity<u8>[a.alloc](4usize);
        buf_push<u8>[a.alloc](&mut v, 7u8);
        destroy v;
        let w: W[a] = W { b: buf_with_capacity<u8>[a.alloc](2usize) };
        destroy w;
    };
    let h = buf_with_capacity<u8>[al](2usize);
    destroy h;
    0
}
//| fn main() -> Int with Alloc {
//|     let a = arena();
//|     with a {
//|         let v: Buf<u8> = Buf::with_capacity(4);
//|         v.push(7u8);
//|     };
//|     let h: Buf<u8> = Buf::with_capacity(2);
//|     h.push(1u8);
//|     destroy a;
//|     0
//| }
