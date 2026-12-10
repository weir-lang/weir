// corpus.md §5.L.16 R-escape-callee-self-borrow ❌ R-Loan
// `link` makes `e` hold a borrow into itself, which its type admits (`W` holds an `&H` and an `H`): `e` keeps its own origin, so `z = e` borrows `e`, which ends with its block (decision 316).
//~ ERROR R-Loan @8
//~ UNCHECKED violation borrow-liveness
enum L: forget copy { Nil, Cons(&H) }
struct H: forget copy { l: L, v: Int }
struct W: forget copy { h: H }
fn link(q: &mut W) -> Unit { let r = &q.h; q.h.l = Cons(r) }
fn main() -> Int {
    let z = W { h: H { l: Nil, v: 0 } };
    {
        let e = W { h: H { l: Nil, v: 7 } };
        link(&mut e);
        z = e;
    };
    match &z.h.l { Cons(p) => (**p).v, Nil => 0 }
}
