// corpus.md §5.W.17 R-canon-callee-pool-region ❌ R-DropRow: a generic canonical clause hands its `T` to a callee whose pool is an allocator over a buffer of the clause's, a region of its own, and the `canon` declaration fixes `T` at a `Box` in the heap (decision 7366)
// `gq`'s pool is `Fb`'s `Alloc`, whose `Free` serves `Fb`'s region and not the heap the row's `Free` serves: the trait row met with it holds nothing (`pool_holds`: a `Free` is held by one that frees its own region, R-Canon clause 11). Unchecked, `ambient` fires where `gq`'s `destroy` reclaims the box with no `Free` for the heap.
//~ ERROR R-DropRow @14
//~ UNCHECKED violation ambient
use std::alloc::{bump_alloc};
handler Fb(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } }
    tail free(q: Mem[_]) { discard q }
    tail resize(q: &mut Mem[_], l: Layout) { () }
}
fn gq<U: drops {a}, q: region>[a: Alloc[q]](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Free }; }
handler HP<T>[fr: Free] for Poke<T> { tail poke(x: T) { let b = array_repeat(0u8, 64); with bk = Fb(array_view_mut(&mut b), 0usize) { gq<T>[bk](x) } } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc, fr: Free]() -> Int { with hc = canon Poke<Box[heap] Int>[fr] { hc.poke(new[al] (1)) } }
