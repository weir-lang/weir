// corpus.md §5.W.4 A-buf-elem-write-whole-variant ✅ R-ShapeStable clause 9: a whole `copy` element holding an enum, written through the `&mut` borrow `buf_mut` lent, keeps that borrow
// The write changes a variant inside the lent element, not which elements the buffer holds: the writer and the element node it borrows keep their dependence on the buffer's shape, so `p` writes again after it (decision 4464).
//~ OUTCOME value 3
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_mut as buf_mut, Buf::index as buf_get};
struct Link: forget copy { next: Option<usize> }
fn set(v: &mut Buf<Link>, i: usize) -> Unit {
    if i < v.len {
        let p = buf_mut<Link>(v, i);
        *p = Link { next: None<usize>() };
        *p = Link { next: Some<usize>(3usize) }
    } else { () }
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_new<Link>[a]();
    buf_push<Link>[a](&mut v, Link { next: Some<usize>(1usize) });
    set(&mut v, 0usize);
    let r = if 0usize < v.len {
        match buf_get<Link>(&v, 0usize).next { Some(n) => n, None => 0usize }
    } else { 9usize };
    destroy[f] v;
    wrap<usize, Int>(r)
}
