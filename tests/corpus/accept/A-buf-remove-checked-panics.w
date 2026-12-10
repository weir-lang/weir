// corpus.md §5.W.4 A-buf-remove-checked-panics ✅ R-EntryFact
// The `_checked` forms of the `Buf` primitives (decision 828) take a `Panic` instead of a fact: `buf_insert_checked` past `len` destroys the element it was handed and panics, which the root's handler makes a halt, as `buf_remove_checked` on an empty `Buf` would.
//~ OUTCOME halt "index out of bounds: the len is 0 but the index is 1"
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::insert_checked as buf_insert_checked, Buf::remove_checked as buf_remove_checked};
struct Cell: destruct { b: Buf<u8>[home] }
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Cell>[a](0usize);
    let b = buf_with_capacity<u8>[a](1usize);
    buf_insert_checked<Cell>[a, p](&mut v, 1usize, Cell { b: b }) on_abort { destroy[f] v };
    let c = buf_remove_checked<Cell>[p](&mut v, 0usize) on_abort { destroy[f] v };
    destroy[f] c;
    destroy[f] v;
    0
}
//| struct Cell {
//|     b: Buf<u8> in home,
//| }
//|
//| fn main() -> Int with Alloc, Free, Panic {
//|     let v: Buf<Cell> = Buf::new();
//|     v.insert(1usize, Cell { b: Buf::with_capacity(1usize) });
//|     let c = v.remove(0usize);
//|     0
//| }
