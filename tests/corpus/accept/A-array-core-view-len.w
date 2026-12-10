// corpus.md §5.W.25 A-array-core-view-len ✅ R-EntryFact: an array's view has the array's length: `let s = array_view(&a)` binds `s.len == n`, and `array_view(&a)` as an argument has length `n`, so `std::slice::range(s, 0, 2)` and `range(array_view(&a), 1, 4)` meet `hi <= s.len`; one generic function over `&Slice[r] T` sums views of an `Int` and a `u8` array
// (1 + 2) + (2 + 3 + 4) + (7 + 8).
//~ OUTCOME value 27
use std::slice::{range as slice_range, get as slice_get};
fn total<T: copy, r: region>(s: &Slice[r] T, f: fn(T) -> Int) -> Int {
    let n = s.len;
    let acc = 0;
    for i in 0usize..n { acc = acc +% f(slice_get<T>(s, i)) };
    acc
}
fn main() -> Int {
    let a = [1, 2, 3, 4];
    let s = array_view(&a);
    let r = slice_range<Int>(s, 0usize, 2usize);
    let q = slice_range<Int>(array_view(&a), 1usize, 4usize);
    let bs = [7u8, 8u8];
    total<Int>(r, |x: Int| -> Int { x }) +% total<Int>(q, |x: Int| -> Int { x })
        +% total<u8>(array_view(&bs), |x: u8| -> Int { from<u8, Int>(x) })
}
