// corpus.md §5.K.58 A-rt-local-owner-alloc-ref-release ✅ R-Residual: `realtime` code places values with `alloc_ref` and `leak_ref` in, frees a node of, destroys and drops owners it made over a fixed buffer, and lends one to a helper that places a value in it
// Their backing `al` is in view, so no use charges `Alloc` or `Free` (R-Owner clause 7, `owner_charge`): `al`'s empty clause row was charged where each owner was made. The neighbours of R-rt-param-owner-alloc-ref and R-rt-param-owner-release. Value 9.
//~ OUTCOME value 9
use std::alloc::{bump_alloc};
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
handler CatchPanic for Panic { raise panic(m: Str) { 0 } }
struct Q: forget { x: Int }
fn place(a: &mut Arena) -> Int { let q = alloc_ref(*a, Q { x: 3 }); q.x }
fn cb() -> Int within realtime {
    let buf = array_repeat(0u8, 65536);
    with al = Fixed(array_view_mut(&mut buf), 0usize) {
        let a = arena[al]();
        let q = alloc_ref(a, Q { x: 1 });
        let l = leak_ref(a, Q { x: 2 });
        let n = q.x +% l.x +% place(&mut a);
        destroy a;
        let p = pool[al]();
        let g = gen_new(p, 3);
        let h = with pa = CatchPanic() { gen_free[pa](p, g) };
        destroy p;
        let s = arena[al]();
        let r = alloc_ref(s, Q { x: 0 });
        n +% h +% r.x
    }
}
fn main() -> Int { cb() }
