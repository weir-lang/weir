// corpus.md §5.K.192 R-bytes-storage-named-borrow-shadowed ❌ R-Store: the boundary of A-bytes-storage-named-borrow, `p` bound to `&mut self.buf` and then shadowed by a borrow of a clause local
// Decision 1920's survivors in `storage_operands`: the `let` guard `storage_field(init).is_some()` → `true`, and `bound_here`'s `ns != Value` → `==` and `&&` → `||`. The operand names a local only where every value binder of that name is a `let` of a field place; under each mutant the second `let p = &mut mine` counted as one, so `bytes_storage(p)` was taken for the field's borrow and accepted, and the arena placed `r` on bytes the clause drops.
//~ ERROR R-Store @19
//~ UNCHECKED violation borrow-liveness
use std::alloc::{bump_alloc};
fn main() -> Int {
    with al = Fixed(array_repeat(0u8, 4096), 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        0
    }
}
handler Fixed(mut buf: Array[4096] u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        let mine = array_repeat(0u8, 4096);
        let p = &mut self.buf;
        let p = &mut mine;
        unsafe {
            mem_from_ptr(bump_alloc(bytes_storage(p), &mut self.used, &l), l.size)
        }
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
