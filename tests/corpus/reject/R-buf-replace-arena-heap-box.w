// corpus.md §5.W.4 R-buf-replace-arena-heap-box ❌ R-TypeBound: `buf_replace` and `slice_replace` put heap boxes in an arena `Buf`
// A mutable view exposes its slots for writes at `buf_slice_mut`, before the view loses the identity of the allocator that must reclaim those slots (R-TypeBound clauses 9–10, decision 14974).
//~ ERROR R-TypeBound @15
//~ ERROR R-TypeBound @17
//~ ERROR R-TypeBound @19
//~ UNCHECKED violation ambient
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push_within_capacity as buf_push_within_capacity, Buf::replace_at as buf_replace, Buf::slice_mut as buf_slice_mut};
use std::slice::{replace_at as slice_replace};
struct P: forget { n: Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let r = with a {
        let v = buf_with_capacity<Box[heap] P>[a.alloc](1usize);
        let b1 = new[al] P { n: 1 };
        if v.len < v.cap { buf_push_within_capacity<Box[heap] P>(&mut v, b1) } else { destroy b1 };
        let b2 = new[al] P { n: 2 };
        if 0usize < v.len { let o = buf_replace<Box[heap] P>(&mut v, 0usize, b2); destroy o } else { destroy b2 };
        let b3 = new[al] P { n: 3 };
        let s = buf_slice_mut<Box[heap] P>(&mut v, 0usize, v.len);
        if 0usize < s.len { let o = slice_replace<Box[heap] P>(&mut *s, 0usize, b3); destroy o } else { destroy b3 };
        let n = v.len;
        destroy v;
        n
    };
    destroy a;
    wrap<usize, Int>(r)
}
//| struct P: forget { n: Int }
//| fn main() -> usize with Alloc, Panic {
//|     let b = new P { n: 7 };
//|     let a = arena();
//|     let r = with a {
//|         let v: Buf<Box<P> in heap> = Buf::with_capacity(1);
//|         if 0usize < v.len() { v[0] = b } else { destroy b };
//|         v.len()
//|     };
//|     destroy a;
//|     r
//| }
