// corpus.md §5.W.27 A-export-called ✅ W-Export, W-Link: `export "C" fn` is a function C calls by its symbol, its capabilities the root's; Weir code calls it as any function, `fn_addr` is its address and `link *p` a C call of what an address is
// Natively `Calls`' linked handler calls `twice` and `sum_of` back through C's convention, as a C library would, and `labs` by its address; under the interpreter its model answers what they do. `sum_of` takes its view as C passes one, an address and a length, and allocates from the root's heap.
//~ OUTCOME value 1542
use std::slice::{index as slice_get};
export "C" fn twice(n: i16) -> i16 { n +% n }
export "C" fn total[a: Alloc[heap]](v: &Slice Int) -> Int link "sum_of" {
    let b = new[a] (0);
    let i = 0usize;
    loop { if i < v.len { *b = *b +% slice_get<Int>(v, i); i = i +% 1usize } else { break () } };
    let n = *b;
    destroy[a] b;
    n
}
extern "C" fn c_labs(n: Int) -> Int with { block } link "labs";
extern "C" fn call_short(f: Ptr[foreign] u8, n: i16) -> i16 with { block } link *f;
extern "C" fn call_view(run: Ptr[foreign] u8, v: &Slice Int) -> Int with { block } link *run;
extern "C" fn call_long(run: Ptr[foreign] u8, n: Int) -> Int with { block } link *run;
effect Calls { tail op short(n: i16) -> i16; tail op sum(v: &Slice Int) -> Int; tail op long(n: Int) -> Int; }
handler ByC for Calls link shared {
    tail short(n: i16) { call_short(fn_addr("twice"), n) }
    tail sum(v: &Slice Int) { call_view(fn_addr("sum_of"), v) }
    tail long(n: Int) { call_long(fn_addr("labs"), n) }
}
handler ByHand for Calls model shared {
    tail short(n: i16) { n +% n }
    tail sum(v: &Slice Int) { if 1usize < v.len { slice_get<Int>(v, 0usize) +% slice_get<Int>(v, 1usize) } else { 0 } }
    tail long(n: Int) { 0 -% n }
}
fn main[c: Calls, a: Alloc[heap]]() -> Int {
    let v: Array[2] Int = [900, 100];
    let same = ptr_addr(fn_addr("twice")) == ptr_addr(fn_addr("sum_of"));
    let here = from<i16, Int>(twice(0i16)) +% total[a](array_view(&v)) -% 1000;
    let n = c.sum(array_view(&v)) +% from<i16, Int>(c.short(0i16 -% 229i16)) +% c.long(0 -% 1000);
    if same { 0 } else { n +% here }
}
