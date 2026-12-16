// corpus.md §5.K.58 A-rt-local-pool-gen-new ✅ R-Residual: `realtime` code allocates through a pool and an arena it created over a fixed buffer, directly, after a move through a call, and in a closure
// Their backing `al` is in view (its dependency names it, decision 698), so each allocation charges `al`'s empty clause row, not `Alloc` (R-Owner clause 7; R-rt-param-owner-alloc is the parameter's). Value 7.
//~ OUTCOME value 7
use std::alloc::{bump_alloc};
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
struct V: forget { x: Int }
fn idp(p: Pool[Int]) -> Pool[Int] { p }
fn cb() -> Int within realtime {
    let buf = array_repeat(0u8, 65536);
    with al = Fixed(array_view_mut(&mut buf), 0usize) {
        let p = pool[al]();
        let g = gen_new(p, 5);
        let q = idp(p);
        let h = gen_new(q, 6);
        let s = arena[al]();
        let f = || -> Int { with s { let v = new[s.alloc] V { x: 7 }; let r = v.x; forget v; r } };
        let n = f();
        destroy q; destroy s; n
    }
}
fn main() -> Int { cb() }
