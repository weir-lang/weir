// corpus.md §5.T A-call-cursor-whole-receiver ✅ R-ShapeStable clause 10: a call's result holding an `&mut List` taken from an `&mut List` depends on no shape of the list, so pushes through it keep it
// No `List` lies in a payload or among the elements of a `List`, so the cursor's borrow points at the referent whole, which no shape change moves: each push through `c` keeps `c`, and `l` is read after its last use (decision 9860; agent benchmark probe `cursor-shape.weir`).
//~ OUTCOME value 2
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push};
struct List: destruct { xs: Buf<Int> }
struct Cursor: forget { l: &mut List, at: usize }
fn cursor(l: &mut List) -> Cursor { Cursor { l: l, at: 0usize } }
fn insert[a: Alloc](c: &mut Cursor, v: Int) -> Unit { buf_push<Int>[a](&mut c.l.xs, v) }
fn main[a: Alloc, f: Free]() -> Int {
    let l = List { xs: buf_new<Int>[a]() };
    let c = cursor(&mut l);
    insert[a](&mut c, 5);
    insert[a](&mut c, 6);
    let n = l.xs.len;
    destroy[f] l;
    wrap<usize, Int>(n)
}
//| struct List { xs: Buf<Int> }
//| struct Cursor { l: &mut List, at: usize }
//| impl List { fn cursor(&mut self) -> Cursor { Cursor { l: self, at: 0 } } }
//| impl Cursor { fn insert(&mut self, v: Int) with Alloc { self.l.xs.push(v) } }
//| let c = l.cursor(); c.insert(5); c.insert(6); l.xs.len()
