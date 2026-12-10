// corpus.md §5.J R-bound-carried-buf-within-helper ❌ R-BoundSupply: a `Buf` holding an in-view arena is moved into place by `replace`; a `within soft` block hands `&mut` of it to an unlimited helper that pops the arena and allocates through it (decision 7279)
// Rewritten over an owner from the budget case of this name, which was R-Residual. The helper's summary records that it runs the backing its parameter brings (R-Owner clause 9), so the block runs `bk` charging nothing for it, held by its atom and clause row (R-BoundSupply clause 7, R-Residual clause 6). Unchecked, `effect-row` fires inside the block.
//~ ERROR R-BoundSupply @19
//~ UNCHECKED violation effect-row
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn hp(y: &mut Buf<Arena>[_]) -> Unit { match buf_pop<Arena>(y) { Some(e) => { let q = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let v = buf_with_capacity<Arena>[al](1usize);
        let w = buf_with_capacity<Arena>[al](1usize);
        buf_push<Arena>[al](&mut w, a);
        let w0 = replace(&mut v, w);
        destroy w0;
        within soft { hp(&mut v) };
        destroy v;
        1
    }
}
