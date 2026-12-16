// corpus.md §5.J R-alias-supply-state-owner-user ❌ R-BoundSupply: a handler whose state holds an arena over a backing whose `alloc` clause writes to `Stdout` is supplied to a function within `{ Bump, Alloc }`
// As R-alias-supply-state-owner-root with a user backing under an alias admitting `Alloc`: the backing's row `{Stdout, block}` is in the instance's clause row (R-BoundSupply clause 2; decision 5061). Unchecked, `effect-row` fires at the backing's write.
//~ ERROR R-BoundSupply @19
//~ UNCHECKED violation effect-row
use std::alloc::{bump_alloc};
limit soft = names only {Bump, Alloc} ground {};
struct Q: forget copy { x: Int }
effect Bump { tail op bump() -> Int; }
handler Loud[s: Stdout](mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) { s.write("refill\n"); unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
handler K(o: Arena) for Bump { tail bump() { let q = alloc_ref(self.o, Q { x: 1 }); q.x } }
fn g[b: Bump]() -> Int within soft { b.bump() }
fn main[s: Stdout]() -> Int {
    let buf = array_repeat(0u8, 4096);
    with l = Loud[s](array_view_mut(&mut buf), 0usize) {
        with k = K(arena[l]()) { g[k]() }
    }
}
