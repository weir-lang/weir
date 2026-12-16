// corpus.md §5.J A-alias-supply-owner-backing-quiet ✅ a pool whose backing's clause row is empty is handed to a function within `{ Alloc }` through a relay within the same alias
// The backing is supplied at `main`'s call of `mid`, its row within `soft`; `mid` passes the pool on, admitted because `mid` runs within `soft` (R-BoundSupply clauses 2, 4).
//~ OUTCOME value 1
use std::alloc::{bump_alloc};
limit soft = names only {Alloc} ground {};
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn rt_p(p: &mut Pool[Int]) -> Int within soft {
    let g = gen_new(*p, 1);
    1
}
fn mid(p: &mut Pool[Int]) -> Int within soft { rt_p(p) }
fn main() -> Int {
    let buf = array_repeat(0u8, 4096);
    with b = Fixed(array_view_mut(&mut buf), 0usize) {
        let p = pool[b]();
        let n = mid(&mut p);
        destroy p;
        n
    }
}
