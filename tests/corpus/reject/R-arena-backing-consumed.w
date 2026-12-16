// corpus.md §5.K.4 R-arena-backing-consumed ❌ R-Escape
// As A-rt-local-arena with the buffer `Fixed`'s field borrows forgotten inside `with s` (found by mutation, decision 641): the owner `s` takes its storage through its backing `al`, so it depends on `al`'s instance and on what its fields borrow (R-Owner clause 5); `work[s.alloc]` and `s`'s release at its scope end run `al`'s clauses, which read the forgotten buffer. The buffer is a field of `Store`, which is not `copy`: forgetting a byte array alone would consume a copy (decision 4865). Object-liveness monitor.
//~ ERROR R-Escape @14
//~ ERROR R-Escape @15
//~ UNCHECKED violation object-liveness
use std::alloc::{bump_alloc};
struct V: forget { x: Int }
fn work[a: Alloc](n: Int) -> Int { let v = new[a] V { x: n }; let r = v.x; forget v; r }
handler Fixed(mut buf: &mut Array[4096] u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn cb() -> Int within realtime {
    let al_buf = Store { b: array_repeat(0u8, 4096) };
    with al = Fixed(&mut al_buf.b, 0usize) { let s = arena[al](); with s {
        forget al_buf;
        work[s.alloc](5)
    } }
}
fn main() -> Int { cb() }
struct Store: forget { b: Array[4096] u8 }
