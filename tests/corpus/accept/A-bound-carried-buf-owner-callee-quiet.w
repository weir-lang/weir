// corpus.md §5.J A-bound-carried-buf-owner-callee-quiet ✅ R-BoundSupply: R-bound-carried-buf-owner-callee's neighbour: the clause the carried capability runs does nothing (decision 7279)
// The carried capability's closed clause row is empty, within `soft`.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) {  up.alloc(l) } tail free(m: Mem[_]) {  up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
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
