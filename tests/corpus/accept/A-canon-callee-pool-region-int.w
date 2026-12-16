// corpus.md §5.W.17 A-canon-callee-pool-region-int ✅ R-Canon: R-canon-callee-pool-region's handler fixed at `Int`, which the callee's pool over a region of its own destroys (decision 7366)
// Destroying an `Int` needs nothing, so the trait row met with `gq`'s pool covers it (R-Canon clause 11).
//~ OUTCOME value 0
use std::alloc::{bump_alloc};
handler Fb(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } }
    tail free(q: Mem[_]) { discard q }
    tail resize(q: &mut Mem[_], l: Layout) { () }
}
fn gq<U: drops {a}, q: region>[a: Alloc[q]](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Free }; }
handler HP<T>[fr: Free] for Poke<T> { tail poke(x: T) { let b = array_repeat(0u8, 64); with bk = Fb(array_view_mut(&mut b), 0usize) { gq<T>[bk](x) } } }
canon Poke<Int> = HP<Int>;
fn main[fr: Free]() -> Int { with hc = canon Poke<Int>[fr] { hc.poke(1) } }
