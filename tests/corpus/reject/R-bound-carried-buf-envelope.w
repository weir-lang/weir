// corpus.md §5.J R-bound-carried-buf-envelope ❌ R-BoundSupply: a closure capturing a `Buf` stores an arena over a user backing whose clauses call a row-less extern into it; a closure typed `fn(&mut Buf<Arena>[_]) -> Unit within soft` is called on the `Buf`, handing it to a helper that pops and destroys the arena (decision 7279)
// Each call of the typed closure is an entry of its envelope, handed what its argument carries: the popped arena's release runs `Bk`'s `free`, so the call holds `bk` by its clause row `{foreign}`, which `soft` excludes (R-Envelope clause 12, R-BoundSupply clauses 1 and 2). A backing is run, held by its atom and clause row (R-BoundSupply clause 7): the budget of the case this one was rewritten from was charged instead, reported as R-Envelope. Unchecked, `effect-row` fires in the callback.
//~ ERROR R-BoundSupply @23
//~ UNCHECKED violation effect-row
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { poke(1); up.alloc(l) }
    tail free(m: Mem[_]) { poke(2); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn hp(y: &mut Buf<Arena>[_]) -> Unit { match buf_pop<Arena>(y) { Some(e) => destroy e, None => () } }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let q = alloc_ref(a, Q { x: 1 });
        let v = buf_with_capacity<Arena>[al](1usize);
        let f = |x: Arena| -> Unit { buf_push<Arena>[al](&mut v, x) };
        f(a);
        let g: fn(&mut Buf<Arena>[_]) -> Unit within soft = |x: &mut Buf<Arena>[_]| -> Unit { hp(x) };
        g(&mut v);
        destroy v;
        1
    }
}
