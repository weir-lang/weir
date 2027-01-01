// corpus.md §5.T A-shape-generic-iter-position-write ✅ R-ShapeStable clause 12: an iterator generic over a closed `T: owned` writes its own `Option` position while its item borrows an element behind its `&List<T>` field
// The handler names no capability on `T`, so the item `v: &T` points at a place of type `T` and at no part inside one; no `T` lies in an `Option<usize>`, so writing `__self.at` keeps `v` (clause 11), as for an `Int` element (decision 10061; agent benchmark probe `payload-borrow-generic.weir`).
//~ OUTCOME value 12
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
use std::iter::{Iterator};
struct Link: forget { next: Option<usize> }
struct List<T>: destruct { vals: Buf<T>, links: Buf<Link> }
struct Iter<T>: forget { list: &List<T>, at: Option<usize> }
handler IterNext<T: owned> for Iterator<Iter<T>[_], &T> shared {
    tail next(__self: &mut Iter<T>[_]) {
        match __self.at {
            Some(i) => {
                let l = __self.list;
                if i < l.links.len {
                    let lk = buf_ref<Link>(&l.links, i);
                    let nx = lk.next;
                    if i < l.vals.len {
                        let v = buf_ref<T>(&l.vals, i);
                        __self.at = nx;
                        return Some<&T>(v)
                    } else { () }
                } else { () };
                None<&T>()
            },
            None => None<&T>(),
        }
    }
}
canon<T: owned> Iterator<Iter<T>[_], &T> = IterNext<T>;
fn main[a: Alloc, f: Free]() -> Int {
    let l = List<Int> { vals: buf_new<Int>[a](), links: buf_new<Link>[a]() };
    buf_push<Int>[a](&mut l.vals, 5);
    buf_push<Int>[a](&mut l.vals, 7);
    buf_push<Link>[a](&mut l.links, Link { next: Some<usize>(1usize) });
    buf_push<Link>[a](&mut l.links, Link { next: None<usize>() });
    let it = Iter<Int> { list: &l, at: Some<usize>(0usize) };
    let t = 0;
    loop {
        match with h = canon Iterator<Iter<Int>[_], &Int> { h.next(&mut it) } {
            Some(x) => { t = t +% *x },
            None => { break },
        }
    };
    destroy[f] l;
    t
}
//| struct Iter<T> { list: &List<T>, at: Option<usize> }
//| impl<T: owned> Iterator for Iter<T> { type Item = &T;
//|     fn next(&mut self) -> Option<&T> { let Some(i) = self.at else { return None }; let l = self.list;
//|         if i < l.links.len() { let nx = l.links[i].next; if i < l.vals.len() { let v = &l.vals[i]; self.at = nx; return Some(v) } }; None } }
