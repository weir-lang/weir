// corpus.md §5.W.2 A-realloc-raw-alloc-abort ✅ R-Edge: `buf_push` grows a full `Buf` through a fallible allocator whose `alloc` aborts: `realloc_raw` ran `resize`, then the `alloc` aborted before any copy or `free`, so `x` is destroyed and `v` still holds its element in its old block, given back once (value -1, trace `full, resize, refuse, s, s, free`)
// `realloc_raw`'s A edge is its `alloc`'s (decision 1420): the guard `on_abort { destroy[a] x }` around it in the prelude's `buf_push` destroys the element being pushed, and the caller's guard destroys `v`, whose block is the one `free` gets.
//~ OUTCOME value -1
//~ TRACE full, resize, refuse, s, s, free
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct S: destruct { n: Int } drop { event("s") }
handler Small[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) { if l.size > 16usize { event("refuse"); abort(0 -% 1) } else { up.alloc(l) } }
    tail free(m: Mem[_]) { event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { event("resize"); up.resize(m, l) }
}
fn main[al: Alloc]() -> Int {
    with a = Small[al] {
        let v = buf_with_capacity<S>[a](1usize);
        buf_push<S>[a](&mut v, S { n: 1 }) on_abort { destroy[a] v };
        event("full");
        buf_push<S>[a](&mut v, S { n: 2 }) on_abort { destroy[a] v };
        event("grown");
        destroy[a] v;
        1
    }
}
