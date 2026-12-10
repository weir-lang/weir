// corpus.md §5.D.1 R-escape-arena-holder-borrow-kept ❌ R-Escape: A-escape-arena-holder-heap-strings's neighbour: the holder declared before the scratch arena is a `Buf<&Int>`, into which the callee pushes a borrow of the arena's box, so it depends on the box and the arena and is refused where it is used after them (R-Escape clauses 1 and 5, R-Store clause 4; decision 9530)
// A holder that can hold a borrow keeps everything the arguments reach, whatever its type names: the narrowing of clause 5 reaches only holders that hold no borrow.
//~ ERROR R-Escape @17
//~ ERROR R-Escape @21
//~ ERROR R-Escape @22
//~ UNCHECKED violation object-liveness
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::pop as buf_pop};
struct P: forget { n: Int }
fn show<r: region>[al: Alloc](x: &Box[r] P, all: &mut Buf<&Int>[_]) -> Unit {
    buf_push<&Int>[al](all, &x.n);
}
fn main[al: Alloc, fr: Free]() -> Int {
    let kept: Buf<&Int>[_] = buf_new<&Int>[al]();
    {
        let scratch = arena[al]();
        let t = with scratch { new[scratch.alloc] P { n: 3 } };
        show[al](&t, &mut kept);
        destroy t;
        destroy scratch;
    };
    let n = match buf_pop<&Int>(&mut kept) { Some(p) => *p, None => 0 };
    destroy[fr] kept;
    n
}
