// A variant literal is its whole layout zeroed, then its tag and fields (core.md §1.3, decision
// 902), so a loop storing a payload-less variant within capacity is one `memset` at `-O2`:
// Replaces tests/native.rs `payload_less_variant_fill_is_memset_at_opt`.
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::push_within_capacity as buf_push_within_capacity};
enum Slot: forget copy { Empty, Full(Int, Int) }
fn main[a: Alloc]() -> Int {
    let v = buf_with_capacity<Slot>[a](64usize);
    let i = 0usize;
    loop {
        if i == 64usize { break () } else { () };
        if v.len < v.cap { buf_push_within_capacity<Slot>(&mut v, Empty) } else { break () };
        i = i +% 1usize;
    };
    buf_push<Slot>[a](&mut v, Full(1, 2));
    let n = v.len;
    destroy[a] v;
    wrap<usize, Int>(n)
}

//> outcome: value 65
//> trace:
