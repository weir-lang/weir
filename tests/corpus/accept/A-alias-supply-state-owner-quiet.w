// corpus.md §5.J A-alias-supply-state-owner-quiet ✅ a handler whose state holds an arena over a backing with an empty clause row is supplied to a function within `{ Bump, Alloc }`, through a relay within the same alias that installs it over an arena it was handed
// The instance's clause row is `{Alloc}`, within `soft`; `mid` installs it over an arena whose backing it does not see, admitted because `mid` is itself within `soft`, and `main`'s call of `mid` holds the backing (R-BoundSupply clauses 2, 4; decision 5061).
//~ OUTCOME value 1
use std::alloc::{bump_alloc};
limit soft = names only {Bump, Alloc} ground {};
struct Q: forget copy { x: Int }
effect Bump { tail op bump() -> Int; }
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
handler K(o: Arena) for Bump { tail bump() { let q = alloc_ref(self.o, Q { x: 1 }); q.x } }
fn g[b: Bump]() -> Int within soft { b.bump() }
fn mid(o: Arena) -> Int within soft { with k = K(o) { g[k]() } }
fn main() -> Int {
    let buf = array_repeat(0u8, 4096);
    with b = Fixed(array_view_mut(&mut buf), 0usize) { mid(arena[b]()) }
}
