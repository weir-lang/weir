// corpus.md §5.T A-shape-position-write-keeps-elem ✅ R-ShapeStable clause 11: a function writing the `Option` position of a holder whose `&List` field it borrowed an element through keeps the element borrow
// `it.at = n.next` writes an `Option<usize>` place: `n: &Node` can borrow into none of its shapes, so the write keeps `n`'s dependence on the shapes of `*it`'s storage and of what it borrows (decision 9980).
//~ OUTCOME value 12
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct Node: forget { val: Int, next: Option<usize> }
struct List: destruct { nodes: Buf<Node> }
struct Iter: forget { list: &List, at: Option<usize> }
fn step(it: &mut Iter) -> Option<&Int> {
    match it.at {
        Some(i) => {
            let l = it.list;
            if i < l.nodes.len {
                let n = buf_ref<Node>(&l.nodes, i);
                it.at = n.next;
                Some<&Int>(&n.val)
            } else { None<&Int>() }
        },
        None => None<&Int>(),
    }
}
fn main[a: Alloc, f: Free]() -> Int {
    let l = List { nodes: buf_new<Node>[a]() };
    buf_push<Node>[a](&mut l.nodes, Node { val: 5, next: Some<usize>(1usize) });
    buf_push<Node>[a](&mut l.nodes, Node { val: 7, next: None<usize>() });
    let it = Iter { list: &l, at: Some<usize>(0usize) };
    let t = 0;
    loop {
        match step(&mut it) {
            Some(x) => { t = t +% *x },
            None => { break },
        }
    };
    destroy[f] l;
    t
}
