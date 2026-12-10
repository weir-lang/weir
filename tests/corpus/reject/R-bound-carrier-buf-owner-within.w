// corpus.md §5.J R-bound-carrier-buf-owner-within ❌ R-BoundSupply: a `within` block within `names only {Alloc, Free} ground {heap, block, halt}` destroys a `Buf<Arena>` holding an arena over a user backing whose clauses call a row-less extern (decision 7157)
// A `Buf`'s release runs the glue of each element, here the arena's release, which runs its backing `bk`'s `free`: the block is entered with `bk` as a carrier the destruction runs, a type argument's elements included, held by its closed clause row `{foreign}` (R-BoundSupply clauses 2, 7). Rewritten over an owner from the budget case R-bound-carrier-buf-budget-within. Unchecked, `effect-row` fires inside the block at the backing's extern call.
//~ ERROR R-BoundSupply @16
//~ UNCHECKED violation effect-row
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
        within soft { destroy v };
        1
    }
}
