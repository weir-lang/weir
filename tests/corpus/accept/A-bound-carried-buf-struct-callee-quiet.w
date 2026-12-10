// corpus.md §5.J A-bound-carried-buf-struct-callee-quiet ✅ R-BoundSupply: R-bound-carried-buf-struct-callee's neighbour: the carried arena's backing runs nothing of its own (decision 7279)
// The carried backing's closed clause row is the root `Alloc`'s, within `soft`. Rewritten over an owner from the budget case of the same name.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
struct Hold: destruct { a: Arena }
fn put[al: Alloc](p: &mut Buf<Hold>[_], x: Hold) -> Unit { buf_push<Hold>[al](p, x) }
fn app(y: &mut Buf<Hold>[_]) -> Unit within soft { match buf_pop<Hold>(y) { Some(e) => destroy e, None => () } }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
        let v = buf_with_capacity<Hold>[al](1usize);
        put[al](&mut v, Hold { a: a });
        app(&mut v);
        destroy v;
        1
    }
}
