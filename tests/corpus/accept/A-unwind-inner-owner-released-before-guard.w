// corpus.md §5.K.59 A-unwind-inner-owner-released-before-guard ✅ R-Escape: an arena owner made inside a guarded expression is released before its guard forgets the buffer its backing borrows
// An abort ends the guarded expression's blocks before it runs the guard (`unwind`), so `s` is released through `al` while `al_buf` is still owned, and then the guard forgets `al_buf` (a `Store`, not `copy`, so the forget ends it): the owner's release does not see the guard's work. Value 0. (kills `src/check/edges.rs:1145:17: delete state.set(x, false); [stmt.delete_call]`, `src/check/edges.rs:1145:30: replace false with true [literal.bool_flip]`)
//~ OUTCOME value 0
use std::alloc::{bump_alloc};
handler Catch for Throw { raise throw(m: Str) { () } }
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn main() -> Int {
    let al_buf = Store { b: array_repeat(0u8, 4096) };
    with al = Fixed(array_view_mut(&mut al_buf.b), 0usize) {
        with c = Catch {
            { let s = arena[al](); c.throw("x") } on_abort { forget al_buf; };
        };
        0
    }
}
struct Store: forget { b: Array[4096] u8 }
