// corpus.md §5.J R-bound-carried-buf-owner-callee ❌ R-BoundSupply: a `Buf<Arena>` holding an arena over a user backing whose clauses call a row-less extern is handed by `&mut` to a function within `soft`, which pops the arena, allocates through it and destroys it (decision 7279)
// An owner behind a borrow is a position as a budget is: the popped arena depends on its stand-in, so the allocation enters the backing the parameter brought (`enters_backings`, R-Owner clause 9) and the call holds `Bk`'s clause row (R-BoundSupply clause 2). Unchecked, `effect-row` fires inside `app` at the backing's extern call.
//~ ERROR R-BoundSupply @17
//~ UNCHECKED violation effect-row
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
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
