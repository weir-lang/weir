// corpus.md §5.T A-shape-generic-cursor-receiver ✅ R-ShapeStable clause 12: a cursor holding an `&mut List<T>`, returned by a method generic over a closed `T: owned`, depends on no shape of the list, so a push through it keeps it
// `cursor` names no capability on `T`, so its code borrows a `List<T>` only where its own typing has one and never a part inside a `T`: no `List<T>` lies in a shape of a `List<T>`, and the call ties `c` to none (clause 10), as for an `Int` element (decision 10061; agent benchmark probe `cursor-shape-generic.weir`).
//~ OUTCOME value 2
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push};
struct List<T>: destruct { xs: Buf<T> }
struct Cursor<T>: forget { l: &mut List<T>, at: usize }
fn cursor<T: owned>(l: &mut List<T>) -> Cursor<T> { Cursor<T> { l: l, at: 0usize } }
fn insert<T: owned drops {a}>[a: Alloc](c: &mut Cursor<T>, v: T) -> Unit { buf_push<T>[a](&mut c.l.xs, v) }
fn push2<T: owned drops {a}>[a: Alloc](l: &mut List<T>, v: T, w: T) -> Unit {
    let c = cursor<T>(l);
    insert<T>[a](&mut c, v);
    insert<T>[a](&mut c, w)
}
fn main[a: Alloc, f: Free]() -> usize {
    let l = List<Int> { xs: buf_new<Int>[a]() };
    push2<Int>[a](&mut l, 5, 6);
    let n = l.xs.len;
    destroy[f] l;
    n
}
//| struct List<T> { xs: Buf<T> }
//| struct Cursor<T> { l: &mut List<T>, at: usize }
//| impl<T: owned> List<T> { fn cursor(&mut self) -> Cursor<T> { Cursor { l: self, at: 0 } } }
//| impl<T: owned + drops {Alloc}> List<T> { fn push2(&mut self, v: T, w: T) with Alloc { let c = self.cursor(); c.insert(v); c.insert(w) } }
