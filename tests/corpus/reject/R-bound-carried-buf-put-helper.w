// corpus.md §5.J R-bound-carried-buf-put-helper ❌ R-BoundSupply: a user function stores an in-view arena into a `Buf` through its `&mut` parameter; a function within `soft` handed the `Buf` hands it on to an unlimited helper that pops and destroys the arena, whose backing calls a row-less extern (decision 7279)
// The helper's summary says it runs the backing of the owner its parameter brought, so the limited callee's does, through its call (R-Owner clause 9's record); the call of `app` holds `bk` by its closed clause row `{foreign}` (R-BoundSupply clauses 2, 7). Rewritten over an owner from the budget case of the same name. Unchecked, `effect-row` fires inside `app`.
//~ ERROR R-BoundSupply @19
//~ UNCHECKED violation effect-row
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn put[al: Alloc](p: &mut Buf<Arena>[_], x: Arena) -> Unit { buf_push<Arena>[al](p, x) }
fn hp(y: &mut Buf<Arena>[_]) -> Unit { match buf_pop<Arena>(y) { Some(e) => destroy e, None => () } }
fn app(p: &mut Buf<Arena>[_]) -> Unit within soft { hp(p) }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
        let v = buf_with_capacity<Arena>[al](1usize);
        put[al](&mut v, a);
        app(&mut v);
        destroy v;
        1
    }
}
