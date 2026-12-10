// corpus.md §5.J R-bound-carried-buf-clause ❌ R-BoundSupply: an op's clause hands the `&mut Buf<Arena>[_]` it was performed with to a function within `soft`, which pops and destroys the arena, whose backing calls a row-less extern (decision 7279)
// The clause's parameter is storage of the perform site's frame whose owner's backing the clause cannot see: what it brings is admitted only in code limited within `soft`, which no clause is (R-BoundSupply clause 4), and the clause's call holds it. Rewritten over an owner from the budget case of the same name. Unchecked, `effect-row` fires inside `app`.
//~ ERROR R-BoundSupply @12
//~ UNCHECKED violation effect-row
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, K} ground {heap, block, halt};
fn app(y: &mut Buf<Arena>[_]) -> Unit within soft { match buf_pop<Arena>(y) { Some(e) => destroy e, None => () } }
effect K { tail op k(p: &mut Buf<Arena>[_]) -> Unit; }
handler KH for K { tail k(p: &mut Buf<Arena>[_]) { app(p) } }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
        let v = buf_with_capacity<Arena>[al](1usize);
        buf_push<Arena>[al](&mut v, a);
        with k = KH { k.k(&mut v) };
        destroy v;
        1
    }
}
