// corpus.md §5.K.203 A-store-write-back-opaque-nine-params ✅ R-Store: A-store-write-back-opaque-param through a callee of nine type parameters, whose opaque bounds are found by name
// (kills `src/check/index.rs:191:9: replace TParams<'a>::positions -> super::names::FxMap<String, usize> with Default::default()`; decision 6231) `push9` takes no capability, so it is abstract in all nine of its type parameters and writes through no value of `T`: the call stores no borrow of `b` through `x` (decision 1840). Past eight parameters `check_fn_call` looks them up through a name map (`TParams::positions`); the mutant's empty map found none, so `x`'s `T` was read as holding an `&mut`, and the call was R-Store. Value 1.
//~ OUTCOME value 1
// --- shared setup ---
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push_within_capacity as buf_push_within_capacity};
fn push9<T, U1, U2, U3, U4, U5, U6, U7, U8>(b: &mut Buf<T>[_], x: T) -> Unit {
    if b.len < b.cap { buf_push_within_capacity<T>(b, x) } else { destroy x; }
}
fn fill2<T>[al: Alloc](n: usize, x: T) -> Buf<T>[_] {
    let b: Buf<T>[_] = buf_with_capacity<T>[al](n) on_abort { destroy x; };
    push9<T, Int, Int, Int, Int, Int, Int, Int, Int>(&mut b, x);
    b
}
fn main[al: Alloc]() -> usize {
    let b = fill2<Int>[al](3usize, 7);
    let n = b.len;
    destroy b;
    n
}
