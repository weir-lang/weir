// corpus.md §5.J A-bound-carried-buf-envelope-quiet ✅ R-BoundSupply: a closure stores an in-view arena into a `Buf`, then a callback typed `within soft` is called with the `Buf`, popping and destroying the arena; its backing runs nothing of its own (decision 7279)
// The argument's carried backing has the root `Alloc`'s closed clause row, within `soft`; with a backing calling a row-less extern the call is refused. Rewritten over an owner from the budget case of the same name.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn hp(y: &mut Buf<Arena>[_]) -> Unit { match buf_pop<Arena>(y) { Some(e) => destroy e, None => () } }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
        let v = buf_with_capacity<Arena>[al](1usize);
        let f = |x: Arena| -> Unit { buf_push<Arena>[al](&mut v, x) };
        f(a);
        let g: fn(&mut Buf<Arena>[_]) -> Unit within soft = |x: &mut Buf<Arena>[_]| -> Unit { hp(x) };
        g(&mut v);
        destroy v;
        1
    }
}
