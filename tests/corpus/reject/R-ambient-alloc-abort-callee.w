// corpus.md §5.G R-ambient-alloc-abort-callee ❌ R-Residual: a function within `{ Alloc, diverge }` calls a helper whose `new` boxes a struct whose glue calls an extern (decision 680)
// An aborting allocation destroys its operand (R-Edge clause 11), so a unit that allocates reaches the glue of the types it names, as one that destroys does (R-NoAmbient clause 2): `rt` reaches `Noisy`'s `foreign` through `mk`. Before decision 680 the call graph followed only `destroy`, so `mk`'s reach had no glue and `rt` was accepted (a hole). The `effect-row` monitor sees only what a run does inside the limited call (core.md §8.22): the unchecked run calls the extern from `main`'s destroy and ends with value 1.
//~ ERROR R-Residual @9
use std::alloc::{bump_alloc};
extern "C" fn log_c(n: Int) -> Int { n }
struct Noisy: destruct { n: Int } drop { log_c(self.n); () }
limit spin = names only {Alloc} ground {diverge};
fn mk[a: Alloc]() -> Box[_] Noisy { new[a] Noisy { n: 1 } }
fn rt[a: Alloc]() -> Box[_] Noisy within spin { mk[a]() }
fn main() -> Int {
    let a_buf = array_repeat(0u8, 4096);
    with a = Bump(array_view_mut(&mut a_buf), 0usize) { let b = rt[a](); destroy b; 1 }
}
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
