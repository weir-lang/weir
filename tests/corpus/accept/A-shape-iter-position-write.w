// corpus.md §5.T A-shape-iter-position-write ✅ R-ShapeStable clause 11: an iterator's `next` writes its own `Option` position while its item borrows a list element behind its `&List` field
// Writing `__self.at` changes the shapes inside that `Option<usize>` place only; the item `n: &Node` can borrow into none of them, so it keeps the variant nodes of the frame and of `**__self` (decision 9980; agent benchmark probe `payload-borrow.weir`).
//~ OUTCOME value 12
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
use std::iter::{Iterator};
struct Node: forget { val: Int, next: Option<usize> }
struct List: destruct { nodes: Buf<Node> }
struct Iter: forget { list: &List, at: Option<usize> }
handler IterNext for Iterator<Iter[_], &Int> shared {
    tail next(__self: &mut Iter[_]) {
        match __self.at {
            Some(i) => {
                let l = __self.list;
                if i < l.nodes.len {
                    let n = buf_ref<Node>(&l.nodes, i);
                    __self.at = n.next;
                    Some<&Int>(&n.val)
                } else { None<&Int>() }
            },
            None => None<&Int>(),
        }
    }
}
canon Iterator<Iter[_], &Int> = IterNext;
fn main[a: Alloc, f: Free]() -> Int {
    let l = List { nodes: buf_new<Node>[a]() };
    buf_push<Node>[a](&mut l.nodes, Node { val: 5, next: Some<usize>(1usize) });
    buf_push<Node>[a](&mut l.nodes, Node { val: 7, next: None<usize>() });
    let it = Iter { list: &l, at: Some<usize>(0usize) };
    let t = 0;
    loop {
        match with h = canon Iterator<Iter[_], &Int> { h.next(&mut it) } {
            Some(x) => { t = t +% *x },
            None => { break },
        }
    };
    destroy[f] l;
    t
}
//| struct Iter { list: &List, at: Option<usize> }
//| impl Iterator for Iter { type Item = &Int;
//|     fn next(&mut self) -> Option<&Int> { let Some(i) = self.at else { return None }; let l = self.list;
//|         if i < l.nodes.len() { let n = &l.nodes[i]; self.at = n.next; Some(&n.val) } else { None } } }
