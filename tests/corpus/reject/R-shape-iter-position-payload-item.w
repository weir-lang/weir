// corpus.md §5.T R-shape-iter-position-payload-item ❌ R-HandOut, R-Loan, R-ShapeStable: an iterator's item borrows the payload of its own `at: Option<usize>` position, which `next` then sets to `None`
// `p: &usize` can borrow into the shapes of the written `Option<usize>` place, so the write retires its variant node and handing `p` out is refused (decision 9980's neighbour).
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @14
//~ ERROR R-ShapeStable @11
//~ UNCHECKED violation shape
use std::iter::{Iterator};
struct Iter: forget { src: &Int, at: Option<usize> }
handler IterNext for Iterator<Iter, &usize> shared {
    tail next(__self: &mut Iter) {
        match &__self.at {
            Some(p) => {
                __self.at = None<usize>();
                Some<&usize>(p)
            },
            None => None<&usize>(),
        }
    }
}
canon Iterator<Iter, &usize> = IterNext;
fn main() -> usize {
    let z = 1;
    let it = Iter { src: &z, at: Some<usize>(4usize) };
    match with h = canon Iterator<Iter, &usize> { h.next(&mut it) } {
        Some(x) => *x,
        None => 0usize,
    }
}
