// corpus.md §5.K.59 A-envelope-maybe-owned-self-homed ✅ R-Envelope: a maybe-owned struct holding its own arena, whose type names its own region, is in scope at a callback call
// An owner holder an abort from `g` would release must find what it depends on owned (the abort at `g()` checked as a trial, `callback_edges`; `admitted_edges` before decision 721), and `c: Cache[s]` names the region it owns itself: that walk starts with `c` seen, so a `c` owned on one path only is not its own lost dependency, and `helper`'s envelope for `g` keeps A. Trace `caught`. (kills `src/check/edges.rs:2189:63: replace Some(id) with None [option.some_to_none]`, `src/check/edges.rs:2189:68: replace id with (id) + 1 [expr.increment]`, `src/check/edges.rs:2189:68: replace id with (id) - 1 [expr.decrement]`)
//~ OUTCOME value ()
//~ TRACE caught
use std::alloc::{bump_alloc};
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct G: destruct { n: Int } drop { event("drop") }
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
struct Node: forget copy { key: Int }
struct Cache: forget { a: Arena, head: Option<Ref[home] Node> }
fn helper(g: fn() -> Unit) -> Unit {
    let buf = array_repeat(0u8, 64);
    with al = Fixed(array_view_mut(&mut buf), 0usize) {
        let s = arena[al]();
        let c = Cache { a: s, head: None<Ref[s] Node> };
        if coin() { forget c; } else { () };
        g()
    }
}
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }) } }
