// corpus.md §5.T A-shape-generic-cursor-inst-borrow-free ✅ R-ShapeStable clause 12: at a call, a type parameter instantiated with a type holding no borrow is closed, so a cursor out of a list of trees is tied to no shape of the list
// `cursor<T>` has no `owned` bound, but `Tn` holds no borrow: `cursor`'s code borrows no part inside a `T`, so although a `List<Tn>` lies among a `List<Tn>`'s elements (the instantiated types alone would tie `c`), its declared types tie nothing and both pushes keep `c` (clause 10; decision 10061).
//~ OUTCOME value 2
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push};
struct List<T>: destruct { xs: Buf<T> }
struct Cursor<T>: forget { l: &mut List<T>, at: usize }
fn cursor<T>(l: &mut List<T>) -> Cursor<T> { Cursor<T> { l: l, at: 0usize } }
struct Tn: destruct { k: Int, kids: List<Tn> }
fn insert[a: Alloc](c: &mut Cursor<Tn>, v: Tn) -> Unit { buf_push<Tn>[a](&mut c.l.xs, v) }
fn main[a: Alloc, f: Free]() -> usize {
    let l = List<Tn> { xs: buf_new<Tn>[a]() };
    let c = cursor<Tn>(&mut l);
    insert[a](&mut c, Tn { k: 1, kids: List<Tn> { xs: buf_new<Tn>[a]() } });
    insert[a](&mut c, Tn { k: 2, kids: List<Tn> { xs: buf_new<Tn>[a]() } });
    let n = l.xs.len;
    destroy[f] l;
    n
}
