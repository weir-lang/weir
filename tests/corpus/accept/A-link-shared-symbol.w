// corpus.md §5.W.27 A-link-shared-symbol ✅ W-Link: several externs link one symbol where their parameters and result travel alike in C: a view is an address and a length, as a borrow and a `usize` are; a result `!` is a call that does not return
// Each module of a program declares the C function it calls at the types it wants. `c_abort`, never reached here, needs no loop after it to type as `Int`.
//~ OUTCOME value 32
use std::slice::{index as slice_get};
extern "C" fn c_strnlen(s: &Slice u8) -> usize with {} link "strnlen" { count(s, 0usize) }
extern "C" fn c_strnlen_in(s: &Array[4] u8, n: usize) -> usize with {} link "strnlen" { count(array_view(s), 0usize) }
extern "C" fn c_abort() -> ! with {} link "abort" { loop { () } }
fn count(s: &Slice u8, i: usize) -> usize {
    if i < s.len { if slice_get<u8>(s, i) == 0u8 { i } else { count(s, i +% 1usize) } } else { i }
}
fn known(n: usize) -> Int { if n < 9usize { wrap<usize, Int>(n) } else { c_abort() } }
fn main() -> Int {
    let b: Array[4] u8 = [7u8, 7u8, 0u8, 7u8];
    let c: Array[3] u8 = [7u8, 7u8, 7u8];
    known(c_strnlen(array_view(&c))) *% 10 +% known(c_strnlen_in(&b, 4usize))
}
