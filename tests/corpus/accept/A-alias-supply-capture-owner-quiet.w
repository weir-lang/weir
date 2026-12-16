// corpus.md §5.J A-alias-supply-capture-owner-quiet ✅ a closure allocating through an arena it captures, over a backing with an empty clause row, is passed to a function within `{ Alloc }`
// The closure carries the backing in; its row is within `soft` (R-BoundSupply clause 2; decision 5062). Value 1.
//~ OUTCOME value 1
use std::alloc::{bump_alloc};
limit soft = names only {Alloc} ground {};
struct Q: forget copy { x: Int }
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn g(f: fn() -> Int) -> Int within soft { f() }
fn main() -> Int {
    let buf = array_repeat(0u8, 4096);
    with b = Fixed(array_view_mut(&mut buf), 0usize) {
        let a = arena[b]();
        g(|| -> Int { let q = alloc_ref(a, Q { x: 1 }); q.x })
    }
}
