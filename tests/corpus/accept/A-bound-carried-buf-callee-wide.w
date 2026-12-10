// corpus.md §5.J A-bound-carried-buf-callee-wide ✅ R-BoundSupply: R-bound-carried-buf-owner-callee's neighbour: the callee's limit admits `foreign` (decision 7279)
// The carried backing's closed clause row `{foreign}` is within the limit. Rewritten over an owner from the budget case of the same name.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt, foreign};
fn app(y: &mut Buf<Arena>[_]) -> Unit within soft { match buf_pop<Arena>(y) { Some(e) => { let y = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let v = buf_with_capacity<Arena>[al](1usize);
        buf_push<Arena>[al](&mut v, a);
        app(&mut v);
        destroy v;
        1
    }
}
