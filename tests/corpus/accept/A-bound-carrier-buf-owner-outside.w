// corpus.md §5.J A-bound-carrier-buf-owner-outside ✅ R-BoundSupply: R-bound-carrier-buf-owner-within's neighbour: the `Buf<Arena>` is destroyed after the `within` block (decision 7157)
// The block runs nothing the buffer carries; its destruction, outside any limit, runs the backing's extern call. Rewritten over an owner from the budget case A-bound-carrier-buf-budget-outside.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
        let v = buf_with_capacity<Arena>[al](1usize);
        buf_push<Arena>[al](&mut v, a);
        let k = within soft { 1 };
        destroy v;
        k
    }
}
