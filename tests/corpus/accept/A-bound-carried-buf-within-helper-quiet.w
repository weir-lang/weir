// corpus.md §5.J A-bound-carried-buf-within-helper-quiet ✅ R-BoundSupply: a `within soft` block runs a helper popping and destroying the arena an in-view `Buf<Arena>` holds, the buffer swapped in by `replace`; the arena's backing runs nothing of its own (decision 7279)
// The carried backing's closed clause row is the root `Alloc`'s, within `soft`; with a backing calling a row-less extern the block is refused. Rewritten over an owner from the budget case of the same name.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn hp(y: &mut Buf<Arena>[_]) -> Unit { match buf_pop<Arena>(y) { Some(e) => destroy e, None => () } }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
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
