// corpus.md §5.D.1 R-callback-ambient-cap-user-alloc ❌ R-Home
// A closure's capability parameter `a: Alloc` with no written region serves the ambient region of the function the closure is written in, fixed at its entry: `g[a](4)` with a user allocator `a`, whose region is its own, is R-Home. Accepted before decision 377, the closure's `destroy b` freed `a`'s box with `f`'s `Free` (ambient monitor); since `a` frees its own boxes (decision 637), the unchecked run frees correctly.
//~ ERROR R-Home @9
use std::alloc::{bump_alloc};
struct R: destruct { n: Int }
handler MyAlloc(mut buf: &mut Slice u8, mut used: usize) for Alloc { fallible alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn f() -> Int {
    let g = fn[a: Alloc] |n: Int| -> Int { let b = new[a] R { n: n }; let m = b.n; destroy b; m };
    let a_buf = array_repeat(0u8, 4096); with a = MyAlloc(array_view_mut(&mut a_buf), 0usize) { g[a](4) }
}
fn main() -> Int { f() }
