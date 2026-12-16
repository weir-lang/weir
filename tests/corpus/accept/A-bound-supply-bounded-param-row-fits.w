// corpus.md §5.J A-bound-supply-bounded-param-row-fits ✅ R-BoundSupply: R-bound-supply-bounded-param-row's neighbour: `main` supplies a bump allocator over a buffer, whose clause row `{}` is within the row `mk`'s parameter is inferred (decision 10901)
// The supplied capability meets both `soft` and `a`'s narrower row, so the limited caller's hand-on to `realtime` holds. Value 1.
//~ OUTCOME value 1
use std::alloc::{bump_alloc};
struct Q: forget copy { x: Int }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn rt[a: Alloc]() -> Unit within realtime { let b = new[a] Q { x: 1 }; destroy[a] b }
fn mk[a: Alloc]() -> Unit within soft { rt[a]() }
fn main() -> Int {
    let buf = array_repeat(0u8, 4096);
    with b = Bump(array_view_mut(&mut buf), 0usize) { mk[b]() };
    1
}
