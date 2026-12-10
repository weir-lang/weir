// corpus.md §5.J R-bound-carried-buf-lock-callee ❌ R-BoundSupply: a function returns a `Buf` holding the arena it was handed; a function within `soft` handed `&Mutex[Buf<Arena>[_]]` runs `with_lock` with a callback handing the payload to a helper that pops and destroys the arena, whose backing calls a row-less extern (decision 7279)
// The callee's `with_lock` runs the helper on the payload behind its parameter: the helper's record reaches the stand-in for the arena behind the mutex, so the limited callee's summary lists its parameter and the call holds the backing `bk` (R-BoundSupply clauses 2, 7). Rewritten over an owner from the budget case of the same name. Unchecked, `effect-row` fires inside `app`.
//~ ERROR R-BoundSupply @19
//~ UNCHECKED violation effect-row
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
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
