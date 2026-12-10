// corpus.md §5.K.23 R-borrow-into-same-struct ❌ R-Escape
// As A-borrow-into-other-struct with `b: A`: `f` stores `&b` through `&mut p`, so `p` holds `b` when its block ends (`may_same`, decision 316).
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
struct A: forget copy { v: Int }
fn f(p: &mut &A, b: &A) -> Unit { *p = b }
fn main() -> Int {
    let a = A { v: 1 };
    let p = &a;
    {
        let b = A { v: 2 };
        f(&mut p, &b);
    };
    p.v
}
