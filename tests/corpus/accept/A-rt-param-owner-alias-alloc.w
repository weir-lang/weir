// corpus.md §5.K.58 A-rt-param-owner-alias-alloc ✅ R-Residual: code within `{ Alloc }` places values in, frees nodes of, destroys and drops owners it is handed over a backing whose clause row is empty, directly and through helpers
// The neighbours of R-rt-param-owner-alloc-ref and R-rt-param-owner-release: each use charges `Alloc` or `Free` (R-Owner clause 7), which `soft` admits (`Alloc` includes `Free`), and `main`'s calls hold the backing `b`, whose clause row is empty (R-BoundSupply). Value 13.
//~ OUTCOME value 13
use std::alloc::{bump_alloc};
limit soft = names only {Alloc} ground {};
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
handler CatchPanic for Panic { raise panic(m: Str) { 0 } }
struct Q: forget { x: Int }
fn place(a: &mut Arena) -> Int { let q = alloc_ref(*a, Q { x: 3 }); q.x }
fn kill(p: Pool[Int]) -> Int { destroy p; 1 }
fn rt_a(a: &mut Arena) -> Int within soft { let q = alloc_ref(*a, Q { x: 1 }); q.x }
fn rt_l(a: &mut Arena) -> Int within soft { let l = leak_ref(*a, Q { x: 2 }); l.x }
fn rt_h(a: &mut Arena) -> Int within soft { place(a) }
fn rt_f(p: Pool[Int]) -> Int within soft {
    let g = gen_new(p, 4);
    let h = with pa = CatchPanic() { gen_free[pa](p, g) };
    destroy p;
    h
}
fn rt_d(p: Pool[Int]) -> Int within soft { destroy p; 1 }
fn rt_k(p: Pool[Int]) -> Int within soft { kill(p) }
fn rt_s(s: Arena) -> Int within soft { 1 }
fn full[al: Alloc]() -> Pool[Int] { let p = pool[al](); let g = gen_new(p, 3); p }
fn main() -> Int {
    let buf = array_repeat(0u8, 65536);
    with b = Fixed(array_view_mut(&mut buf), 0usize) {
        let a = arena[b]();
        let n = rt_a(&mut a) +% rt_l(&mut a) +% rt_h(&mut a);
        destroy a;
        let s = arena[b]();
        let r = alloc_ref(s, Q { x: 5 });
        n +% rt_f(pool[b]()) +% rt_d(full[b]()) +% rt_k(full[b]()) +% rt_s(s)
    }
}
