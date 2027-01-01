// corpus.md §5.T R-shape-iter-mut-container-push ❌ R-Loan: a holder of `&mut List` pushes onto the list's `Buf` while an item borrowed from it is live
// The push may move the elements: `n` depends on the `Buf`'s shape, which the call retires, and the push ends the loan `n` holds (R-Loan) (decision 9980's neighbour).
//~ ERROR R-Loan @16
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct Node: forget { val: Int, next: Option<usize> }
struct List: destruct { nodes: Buf<Node> }
struct IterM: forget { list: &mut List, at: Option<usize> }
fn step[a: Alloc](it: &mut IterM) -> Int {
    match it.at {
        Some(i) => {
            if i < it.list.nodes.len {
                let n = buf_ref<Node>(&it.list.nodes, i);
                it.at = n.next;
                buf_push<Node>[a](&mut it.list.nodes, Node { val: 9, next: None<usize>() });
                n.val
            } else { 0 }
        },
        None => 0,
    }
}
fn main[a: Alloc, f: Free]() -> Int {
    let l = List { nodes: buf_new<Node>[a]() };
    buf_push<Node>[a](&mut l.nodes, Node { val: 5, next: None<usize>() });
    let it = IterM { list: &mut l, at: Some<usize>(0usize) };
    let v = step[a](&mut it);
    destroy[f] l;
    v
}
