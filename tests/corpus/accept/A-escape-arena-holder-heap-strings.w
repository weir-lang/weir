// corpus.md §5.D.1 A-escape-arena-holder-heap-strings ✅ R-Escape clause 5: a heap `Buf<String>` declared before a scratch arena and handed `&mut` beside a borrow into it gains no owner of the arena, its type having no part that could hold the arena's storage unnamed, so it is read after the arena ends (R-Store clause 10; decision 9530; value 5)
// The design's first selling example (design.md §1.2): parse into an arena, keep results in a long-lived buffer, free the arena whole. Refused before decision 9530 (`kept` held to reach `scratch`). Neighbour: R-escape-arena-holder-borrow-kept, whose holder holds a borrow.
//~ OUTCOME value 5
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::pop as buf_pop};
use std::string::{String, String::from_str as str_from, String::byte_len as s_len};
struct P: forget { n: Int }
fn show<r: region>[al: Alloc](x: &Box[r] P, all: &mut Buf<String[_]>[_]) -> Unit {
    buf_push<String[_]>[al](all, str_from[al]("node"));
    buf_push<String[_]>[al](all, str_from[al]("leaf"))
}
fn main[al: Alloc, fr: Free]() -> Int {
    let kept: Buf<String[_]>[_] = buf_new<String[_]>[al]();
    {
        let scratch = arena[al]();
        let t = with scratch { new[scratch.alloc] P { n: 3 } };
        show[al](&t, &mut kept);
        destroy t;
        destroy scratch;
    };
    let n = match buf_pop<String[_]>(&mut kept) { Some(s) => { let m = s_len(&s); destroy[fr] s; m }, None => 0usize };
    let k = kept.len +% n;
    destroy[fr] kept;
    wrap<usize, Int>(k)
}
