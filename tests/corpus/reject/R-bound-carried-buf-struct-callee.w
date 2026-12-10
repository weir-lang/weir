// corpus.md §5.J R-bound-carried-buf-struct-callee ❌ R-BoundSupply: a user function stores a struct holding an in-view arena into a `Buf`; a function within `soft` pops the struct and destroys it, releasing the arena, whose backing calls a row-less extern (decision 7279)
// The arena is a field of the stored struct: the stand-in below the callee's parameter is the struct's owner position's, which the destruction reaches (R-BoundSupply clauses 2, 7). Rewritten over an owner from the budget case of the same name. Unchecked, `effect-row` fires inside `app`.
//~ ERROR R-BoundSupply @19
//~ UNCHECKED violation effect-row
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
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
