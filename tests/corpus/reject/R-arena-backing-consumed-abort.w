// corpus.md §5.K.4 R-arena-backing-consumed-abort ❌ R-Escape
// As R-arena-backing-consumed, released by an abort: `c.boom()` unwinds `s`'s scope after the buffer `Fb`'s field borrows is forgotten, and the release gives `s`'s chunks back through `al`, whose `free` reads it (decision 641). The buffer is a field of `Store`, which is not `copy`: forgetting a byte array alone would consume a copy (decision 4865). Object-liveness monitor.
//~ ERROR R-Escape @22
//~ UNCHECKED violation object-liveness
use std::alloc::{bump_alloc};
struct V: forget { x: Int }
fn work[a: Alloc](n: Int) -> Int { let v = new[a] V { x: n }; let r = v.x; forget v; r }
handler Fb(mut buf: &mut Array[8192] u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } }
    tail free(q: Mem[_]) { discard q; let n = bytes_len(array_view(&*self.buf)); () }
    tail resize(q: &mut Mem[_], l: Layout) { () }
}
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
fn main() -> Int {
    let al_buf = Store { b: array_repeat(0u8, 8192) };
    with al = Fb(&mut al_buf.b, 0usize) {
        with c = Catch {
            let s = arena[al]();
            let n: Int = with s { work[s.alloc](5) };
            forget al_buf;
            c.boom()
        }
    }
}
struct Store: forget { b: Array[8192] u8 }
