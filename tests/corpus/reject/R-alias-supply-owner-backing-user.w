// corpus.md §5.J R-alias-supply-owner-backing-user ❌ R-BoundSupply: a pool whose backing's `alloc` clause writes to `Stdout` is handed to a function within `{ Alloc }`
// As R-alias-supply-owner-backing-root with a user backing (decision 4957). Unchecked, `effect-row` fires at the clause's write.
//~ ERROR R-BoundSupply @20
//~ UNCHECKED violation effect-row
use std::alloc::{bump_alloc};
limit soft = names only {Alloc} ground {};
handler Loud[s: Stdout](mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) { s.write("refill\n"); unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
fn rt_p(p: &mut Pool[Int]) -> Int within soft {
    let g = gen_new(*p, 1);
    1
}
fn main[s: Stdout]() -> Int {
    let buf = array_repeat(0u8, 4096);
    with b = Loud[s](array_view_mut(&mut buf), 0usize) {
        let p = pool[b]();
        let n = rt_p(&mut p);
        destroy p;
        n
    }
}
