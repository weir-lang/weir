// corpus.md §5.W.4 A-glue-pool-arena-owner-free ✅ R-DropRow: `destroy[fr] t` of a struct with no destructor of its own makes `fr` the pool its nested `Buf` glue draws from, and the arena's owner serves the glue's `Free[home]`
// `Tree` has no `drop`, so `fr` is the pool (R-DropRow clause 9, decision 648), not the `Buf` field's positional capability: `fr` serves `heap`, not `a`, and where no pool capability serves the glue's `Free[a]` the owner of `a` does (clause 18, decision 552). The run passed `fr` to the first field's glue and stopped at `violation[ambient]` in `free_raw` (decision 1120; found by the mutation fuzzer from A-glue-recursive-through-buf). Value 7.
//~ OUTCOME value 7
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity};
struct Tree: destruct { v: Int, kids: Buf<Tree[home]>[home] }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a {
        let t = Tree { v: 1, kids: buf_with_capacity<Tree[a]>[a.alloc](1usize) };
        destroy[fr] t;
    };
    7
}
