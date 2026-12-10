// corpus.md §5.W.9 R-slice-view-outside-unsafe ❌ R-UnsafeScope: `ptr_slice` outside `unsafe`
// Making a view asserts that its slots lie in one live allocation: `unsafe` code's obligation.
//~ ERROR R-UnsafeScope @5
use std::buf::{Buf};
fn view<r: region>(v: &Buf<Int>[r]) -> &Slice[r] Int { ptr_slice(v.data, v.len) }
fn main() -> Int { 0 }
