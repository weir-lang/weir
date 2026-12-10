// corpus.md §5.K.23 A-borrow-into-other-struct ✅ R-borrow-into-same-struct's neighbour
// `f` may store a borrow it was handed through `&mut p`, but `p: &A` cannot borrow a `B`, whose parts are `B` and `Int`: `p` gains no origin of `b`, and reads `a` after `b`'s block (`may_same`, decision 316). Value 1.
//~ OUTCOME value 1
struct A: forget copy { v: Int }
struct B: forget copy { n: Int }
fn f(p: &mut &A, b: &B) -> Unit { () }
fn main() -> Int {
    let a = A { v: 1 };
    let p = &a;
    {
        let b = B { n: 2 };
        f(&mut p, &b);
    };
    p.v
}
