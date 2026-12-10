// corpus.md §5.J R-bound-carried-buf-lock ❌ R-BoundSupply: a user function stores an arena into a `Buf`; the `Buf` is put in a mutex and, inside a `within soft` block, `with_lock` hands it to a helper that pops the arena and allocates through it (decision 7279)
// Rewritten over an owner from the budget case of this name, which was R-Residual. The block runs the backing of the arena the payload holds, in view, through the helper's record of its parameter, charging nothing for it: it is held by its atom and clause row, `{foreign}` (R-BoundSupply clauses 1, 7). Unchecked, `effect-row` fires inside the block.
//~ ERROR R-BoundSupply @18
//~ UNCHECKED violation effect-row
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn put[al: Alloc](p: &mut Buf<Arena>[_], x: Arena) -> Unit { buf_push<Arena>[al](p, x) }
fn hp(y: &mut Buf<Arena>[_]) -> Unit { match buf_pop<Arena>(y) { Some(e) => { let q = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }
fn main[al: Alloc, lk: Lock]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let v = buf_with_capacity<Arena>[al](1usize);
        put[al](&mut v, a);
        let m = mutex<Buf<Arena>[_]>(v);
        within soft { lk.with_lock(&m, |x: &mut Buf<Arena>[_]| -> Unit { hp(x) }) };
        destroy m;
        1
    }
}
