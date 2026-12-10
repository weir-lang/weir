// corpus.md §5.W.3 A-ensures-op-fallible-payload ✅ R-EnsureFact: a `fallible` op declares `Some(n) => n <= b.len`; one clause names its parameter `n`, the guard's binder, and aborts past three bytes, and a forwarding handler's clause returns its own perform of the op
// An `abort(v)` returns nothing to the perform, so it owes nothing; the op's atoms speak of the op's parameter names, which a clause binds by position, and a returned perform owes them over its ghosts as a returned call does (clauses 2, 5, 7).
//~ OUTCOME value 5
use std::slice::{get as slice_get};
effect Count { fallible op count(b: &Slice[_] u8) -> Option<usize> ensures Some(n) => n <= b.len; }
handler Named for Count {
    fallible count(n: &Slice[_] u8) { if n.len > 3usize { abort(9u8) } else { Some<usize>(n.len) } }
}
handler Fwd[c: Count] for Count { fallible count(y: &Slice[_] u8) { c.count(y) } }
fn last[c: Count](b: &Slice[_] u8) -> u8 {
    match c.count(b) {
        Some(n) => if n < 1usize { 0u8 } else { slice_get<u8>(b, sub_proved(n, 1usize)) },
        None => 1u8,
    }
}
fn main() -> u8 {
    let a = array_repeat(5u8, 2usize);
    let s = array_view(&a);
    with c = Named { with d = Fwd[c] { last[d](s) } }
}
