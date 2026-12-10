// corpus.md §5.J A-bound-carrier-buf-owner-within-quiet ✅ R-BoundSupply: R-bound-carrier-buf-owner-within's neighbour: the element arena's backing runs nothing of its own (decision 7157)
// The element's carrier `bk` has the root `Alloc`'s closed clause row, within `soft`. Rewritten over an owner from the budget case A-bound-carrier-buf-budget-within-quiet.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
        let v = buf_with_capacity<Arena>[al](1usize);
        buf_push<Arena>[al](&mut v, a);
        within soft { destroy v };
        1
    }
}
