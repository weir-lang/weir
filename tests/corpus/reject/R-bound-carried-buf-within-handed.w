// corpus.md §5.J R-bound-carried-buf-within-handed ❌ R-BoundSupply: an unlimited function handed `&mut Buf<Arena>[_]` runs, in a `within soft` block, a helper that pops and destroys the arena, whose backing calls a row-less extern (decision 7279)
// The block runs the backing of an owner its function was handed and cannot see: admitted only where that function is itself within `soft`, whose callers hold it (R-BoundSupply clause 4). Rewritten over an owner from the budget case of the same name. Unchecked, `effect-row` fires inside the block.
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn hp(y: &mut Buf<Arena>[_]) -> Unit { match buf_pop<Arena>(y) { Some(e) => destroy e, None => () } }
fn ex(p: &mut Buf<Arena>[_]) -> Unit { within soft { hp(p) } }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
        let v = buf_with_capacity<Arena>[al](1usize);
        buf_push<Arena>[al](&mut v, a);
        ex(&mut v);
        destroy v;
        1
    }
}
