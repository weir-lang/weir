// corpus.md §5.K.58 R-rt-owner-release-mixed-backing ❌ R-Residual: code within `names only {}` destroys a pool it made over a backing in view that holds an arena it was handed
// R-Owner clause 7: a use of the owners a value reaches charges `role`'s atom when any of them may run a backing out of view (`backing_unseen`), even where another's backing is in view. `q`'s backing `al` (clause row empty) is in view, but `q` holds `a`, an arena `rt` was handed, so `destroy q` releases `a` through the backing its caller chose and charges `Free`, which `none` excludes. Charging only when no backing is in view at all accepted it. Unchecked, `effect-row` fires where `destroy q` frees `a`'s value through the root `Alloc` inside `rt`. The neighbour of R-rt-param-owner-release and A-rt-local-owner-alloc-ref-release. (kills `replace || with && in Checker<'p>::owner_charge`)
//~ ERROR R-Residual @14
//~ UNCHECKED violation effect-row
use std::alloc::{bump_alloc};
limit none = names only {} ground {};
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
struct Q: forget { x: Int }
fn rt(a: Arena) -> Int within none {
    let buf = array_repeat(0u8, 65536);
    with al = Fixed(array_view_mut(&mut buf), 0usize) {
        let q = pool[al]();
        let g = gen_new(q, Some<Arena>(a));
        destroy q;
        1
    }
}
fn main[al: Alloc]() -> Int { let a = arena[al](); let r = alloc_ref(a, Q { x: 5 }); rt(a) }
