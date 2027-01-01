// corpus.md §5.T R-shape-iter-own-payload-item ❌ R-HandOut, R-Loan, R-ShapeStable: an iterator's item borrows into the payload of its own `Option<Node>` field, which `next` then sets to `None`
// The write changes the shapes inside `__self.cur`, among which the `Node` payload `r` points into: `r` depends on the retired variant node, so handing it out is refused, as handing out a borrow of the argument at all is (R-HandOut clause 7) (decision 9980's neighbour).
//~ ERROR R-HandOut @12
//~ ERROR R-Loan @17
//~ ERROR R-ShapeStable @13
//~ UNCHECKED violation shape
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
use std::iter::{Iterator};
struct Node: forget { val: Int, next: Option<usize> }
struct Iter: forget { src: &Int, cur: Option<Node> }
handler IterNext for Iterator<Iter, &Int> shared {
    tail next(__self: &mut Iter) {
        match &__self.cur {
            Some(c) => {
                let r = &c.val;
                __self.cur = None<Node>();
                Some<&Int>(r)
            },
            None => None<&Int>(),
        }
    }
}
canon Iterator<Iter, &Int> = IterNext;
fn main() -> Int {
    let z = 1;
    let it = Iter { src: &z, cur: Some<Node>(Node { val: 5, next: None<usize>() }) };
    match with h = canon Iterator<Iter, &Int> { h.next(&mut it) } {
        Some(x) => *x,
        None => 0,
    }
}
