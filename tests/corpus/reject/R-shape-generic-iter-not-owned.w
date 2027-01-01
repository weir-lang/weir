// corpus.md §5.T R-shape-generic-iter-not-owned ❌ R-Escape, R-ShapeStable: R-ShapeStable clause 12, a type parameter not `owned` is not closed in the code that names it, so an iterator's position write still retires the item it borrowed behind its `&List<T>` field, which a cell in the list keeps from being frozen (clause 4)
// `T` may hold a borrow, so the handler judges it as any type: a `T` may lie in the `Option<usize>` `__self.at`, the write retires `v`, and returning it is R-Escape, its payload borrow R-ShapeStable (clauses 6, 11); A-shape-generic-iter-position-write is the `owned` form (decision 10061).
//~ ERROR R-Escape @21
//~ ERROR R-ShapeStable @21
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
use std::iter::{Iterator};
struct Link: forget { next: Option<usize> }
struct List<T>: destruct { vals: Buf<T>, links: Buf<Link>, hits: Atomic[u64] }
struct Iter<T>: forget { list: &List<T>, at: Option<usize> }
handler IterNext<T> for Iterator<Iter<T>[_], &T> shared {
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
canon<T> Iterator<Iter<T>[_], &T> = IterNext<T>;
fn main[a: Alloc, f: Free]() -> Int {
    let l = List<Int> { vals: buf_new<Int>[a](), links: buf_new<Link>[a](), hits: atomic(0u64) };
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
