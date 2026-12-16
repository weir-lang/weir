// corpus.md §5.K.59 R-envelope-owner-backing-forgotten ❌ R-Escape, R-Envelope: an arena owner whose backing's buffer is forgotten is in scope at a callback call: its release on the abort path would use the lost buffer
// An owner an abort from `g` unwinds is released through its backing there (R-Owner clause 5), so what it depends on must be owned at the call (the abort at `g()` checked as a trial, `callback_edges`; `admitted_edges` before decision 721): `s` depends on `al`, whose field borrows `buf.b`, forgotten with `buf` before `g()` (`Store` is not `copy`; forgetting a byte array alone would consume a copy, decision 4865). `helper`'s envelope for `g` excludes A, so passing an aborting closure is R-Envelope; the normal path's release at the `with`'s end is R-Escape. (kills `src/check/edges.rs:2204:17: replace (flow.get(id) && !...w, id) && lost(id)) with ((flow.get(id)...id).is_some())) [logical.or_remove_right]`, `src/check/edges.rs:2208:21: replace || with && in Checker<'p>::admitted_edges`, `src/check/edges.rs:2189:58: replace id with (id) + 1 [expr.increment]`)
//~ ERROR R-Escape @15
//~ ERROR R-Envelope @17
use std::alloc::{bump_alloc};
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct G: destruct { n: Int } drop { event("drop") }
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn helper(g: fn() -> Unit) -> Unit {
    let buf = Store { b: array_repeat(0u8, 64) };
    with al = Fixed(array_view_mut(&mut buf.b), 0usize) {
        let s = arena[al]();
        forget buf;
        g()
    }
}
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }) } }
struct Store: forget { b: Array[64] u8 }
