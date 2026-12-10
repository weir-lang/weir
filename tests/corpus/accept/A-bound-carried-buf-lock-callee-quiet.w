// corpus.md §5.J A-bound-carried-buf-lock-callee-quiet ✅ R-BoundSupply: R-bound-carried-buf-lock-callee's neighbour: the carried arena's backing runs nothing of its own (decision 7279)
// The carried backing's closed clause row is the root `Alloc`'s, within `soft`. Rewritten over an owner from the budget case of the same name.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn mk[al: Alloc](x: Arena) -> Buf<Arena>[_] { let v = buf_with_capacity<Arena>[al](1usize); buf_push<Arena>[al](&mut v, x); v }
fn hp(y: &mut Buf<Arena>[_]) -> Unit { match buf_pop<Arena>(y) { Some(e) => destroy e, None => () } }
fn app[lk: Lock](m: &Mutex[Buf<Arena>[_]]) -> Unit within soft { lk.with_lock(m, |x: &mut Buf<Arena>[_]| -> Unit { hp(x) }) }
fn main[al: Alloc, lk: Lock]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
        let v = mk[al](a);
        let m = mutex<Buf<Arena>[_]>(v);
        app[lk](&m);
        destroy m;
        1
    }
}
