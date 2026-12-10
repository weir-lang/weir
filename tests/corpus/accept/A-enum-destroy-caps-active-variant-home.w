// corpus.md §5.T A-enum-destroy-caps-active-variant-home ✅ `destroy[fr] e` of an enum takes `fr` as a pool, whichever variant is active: `H2`'s `Free[home]` for arena `a` is the owner's `free` (R-DropRow clause 9, decision 1122)
// The checker used to pass `fr` to `H1`'s drop, the first over all variants, and the run to the active `B`'s `H2`, whose `destroy[f] b` then freed `a`'s storage through `fr` (`violation[ambient]`). Value 0.
//~ OUTCOME value 0
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity};
struct H1: destruct { x: Int } drop[f: Free] { () }
struct H2: destruct { b: Buf<u8>[home] } drop[f: Free[home]] { let b = self.b; destroy[f] b }
enum E: destruct { A(H1), B(H2[home]) }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a {
        let e = B(H2 { b: buf_with_capacity<u8>[a.alloc](1usize) });
        destroy[fr] e;
    };
    0
}
