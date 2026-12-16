// corpus.md §5.K.4 A-arena-backing-consumed-after-release ✅ R-Escape Once the owner `s` is destroyed, nothing runs its backing's clauses again, so the buffer `Fixed`'s field borrows may be forgotten (with `Store`, which holds it and is not `copy`); the owner `t`, released at its block's end, likewise (decision 641)
//~ OUTCOME value 10
use std::alloc::{bump_alloc};
struct V: forget { x: Int }
fn work[a: Alloc](n: Int) -> Int { let v = new[a] V { x: n }; let r = v.x; forget v; r }
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn cb() -> Int within realtime {
    let al_buf = Store { b: array_repeat(0u8, 16384) };
    with al = Fixed(array_view_mut(&mut al_buf.b), 0usize) {
        let s = arena[al]();
        let n = with s { work[s.alloc](5) };
        destroy s;
        let m = { let t = arena[al](); with t { work[t.alloc](5) } };
        forget al_buf;
        n +% m
    }
}
fn main() -> Int { cb() }
struct Store: forget { b: Array[16384] u8 }
