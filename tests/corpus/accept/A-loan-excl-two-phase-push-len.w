// corpus.md §5.S.2 A-loan-excl-two-phase-push-len ✅ `buf_push(&mut v, v.len)`: an `&mut` call operand is reserved while later operands read its place
// Two-phase: the operand `&mut v` ends nothing until the call activates it, so reading `v.len` for the second operand is no use of an ended loan; activation then writes what `buf_push`'s footprint says (decision 644). Value 1.
//~ OUTCOME value 1
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get};
fn main[a: Alloc, f: Free]() -> usize {
    let v = buf_with_capacity<usize>[a](2usize);
    buf_push<usize>[a](&mut v, 7usize);
    buf_push<usize>[a](&mut v, v.len);
    let r = if 1usize < v.len { buf_get<usize>(&v, 1usize) } else { 0usize };
    destroy[f] v;
    r
}
