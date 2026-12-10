// corpus.md §5.T R-shape-generic-cursor-inst-borrow ❌ R-Escape: R-ShapeStable clause 12, at a call, a type parameter instantiated with a type holding a borrow is not closed, so a cursor out of a list of such trees stays tied to the list's shape
// `Tr` holds an `&Int`, so `cursor<Tr>`'s `T` is not closed: a `List<Tr>` lies among a `List<Tr>`'s elements and the call ties `c` to `l`'s shape, which the first push through `c` changes; A-shape-generic-cursor-inst-borrow-free is the borrow-free form (clause 10; decision 10061).
//~ ERROR R-Escape @17
//~ ERROR R-Escape @18
//~ ERROR R-Escape @19
//~ ERROR R-Escape @20
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push};
struct List<T>: destruct { xs: Buf<T> }
struct Cursor<T>: forget { l: &mut List<T>, at: usize }
fn cursor<T>(l: &mut List<T>) -> Cursor<T> { Cursor<T> { l: l, at: 0usize } }
struct Tr: destruct { r: &Int, kids: List<Tr> }
fn insert[a: Alloc](c: &mut Cursor<Tr>, v: Tr) -> Unit { buf_push<Tr>[a](&mut c.l.xs, v) }
fn main[a: Alloc, f: Free]() -> usize {
    let z = 0;
    let l = List<Tr> { xs: buf_new<Tr>[a]() };
    let c = cursor<Tr>(&mut l);
    insert[a](&mut c, Tr { r: &z, kids: List<Tr> { xs: buf_new<Tr>[a]() } });
    insert[a](&mut c, Tr { r: &z, kids: List<Tr> { xs: buf_new<Tr>[a]() } });
    let n = l.xs.len;
    destroy[f] l;
    n
}
