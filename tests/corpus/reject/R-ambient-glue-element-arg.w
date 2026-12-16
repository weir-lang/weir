// corpus.md §5.G R-ambient-glue-element-arg ❌ R-Residual: a function within `{ Alloc, diverge }` destroys a `Buf<Noisy>`, whose glue destroys its elements with `destroy_raw`, and `Noisy`'s glue calls an extern (decision 680)
// What a destroy runs is the glue of every struct its type holds, a type argument included: `Buf`'s glue destroys its `T` from raw storage (R-NoAmbient clause 2). Before decision 680 the destroy charged only `Buf`'s own glue, whose `destroy_raw` of an abstract `T` charged nothing, so `rt` was accepted (a hole). The `effect-row` monitor sees only what a run does inside the limited call (core.md §8.22), and the unchecked run reaches no excluded atom there: it ends with value 1.
//~ ERROR R-Residual @10
use std::alloc::{bump_alloc};
use std::buf::{Buf::with_capacity as buf_with_capacity};
extern "C" fn log_c(n: Int) -> Int { n }
struct Noisy: destruct { n: Int } drop { log_c(self.n); () }
limit spin = names only {Alloc} ground {diverge};
fn rt[a: Alloc]() -> Int within spin {
    let v = buf_with_capacity<Noisy>[a](1usize); destroy v; 1
}
fn main() -> Int {
    let a_buf = array_repeat(0u8, 4096);
    with a = Bump(array_view_mut(&mut a_buf), 0usize) { rt[a]() }
}
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
