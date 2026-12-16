// corpus.md §5.K.56 R-ambient-rc-abort-callee ❌ R-Residual: a function within `{ Alloc, diverge }` calls a helper whose `rc` allocates a struct whose glue calls an extern (decision 680)
// As R-ambient-alloc-abort-callee with the built-in `rc` for `new`: an aborting `rc`, `gen_new` or `destroy_raw` destroys a value by its type (`builtin_destroys`, R-Edge clause 11), so `mk` reaches the glue of the structs it names and `rt` reads `Noisy`'s `foreign` through it (R-NoAmbient clause 2). The `effect-row` monitor sees only what a run does inside the limited call (core.md §8.22), and the unchecked run reaches no excluded atom there: it ends with value 1. (kills `replace builtin_destroys -> bool with false`)
//~ ERROR R-Residual @9
use std::alloc::{bump_alloc};
extern "C" fn log_c(n: Int) -> Int { n }
struct Noisy: destruct { n: Int } drop { log_c(self.n); () }
limit spin = names only {Alloc} ground {diverge};
fn mk[a: Alloc]() -> Rc[_] Noisy { rc[a](Noisy { n: 1 }) }
fn rt[a: Alloc]() -> Rc[_] Noisy within spin { mk[a]() }
fn main() -> Int {
    let a_buf = array_repeat(0u8, 4096);
    with a = Bump(array_view_mut(&mut a_buf), 0usize) { let b = rt[a](); destroy b; 1 }
}
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
