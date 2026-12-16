// corpus.md §5.K.47 A-abort-past-owner-lost-backing-halts ✅ R-Escape: as R-arena-backing-consumed-abort with `s` declared outside the aborted `with` and a halting clause: the abort releases nothing that depends on the forgotten buffer
// (kills `src/check/edges.rs:1179:37: replace > with >=` in `Checker<'p>::unwind`) Halt "boom". The buffer is a field of `Store`, which is not `copy`, so `forget al_buf` ends it (decision 4865).
//~ OUTCOME halt "boom"
use std::alloc::{bump_alloc};
struct V: forget { x: Int }
fn work[a: Alloc](n: Int) -> Int { let v = new[a] V { x: n }; let r = v.x; forget v; r }
handler Fb(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } }
    tail free(q: Mem[_]) { discard q; let n = bytes_len(&*self.buf); () }
    tail resize(q: &mut Mem[_], l: Layout) { () }
}
effect Ex { raise op boom() -> !; }
handler Catch[f: Fatal] for Ex { raise boom() { f.fatal("boom") } }
fn main[f: Fatal]() -> Int {
    let al_buf = Store { b: array_repeat(0u8, 8192) };
    with al = Fb(array_view_mut(&mut al_buf.b), 0usize) {
        let s = arena[al]();
        let n: Int = with s { work[s.alloc](5) };
        forget al_buf;
        with c = Catch[f] { c.boom() }
    }
}
struct Store: forget { b: Array[8192] u8 }
