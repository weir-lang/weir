// A pool born in an enum's payload grown through a `&mut` binder of a borrowing `match`: past the `match`, a handle made in an earlier one reads the payload's pool.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
enum O: destruct { Has(S[home]), Not }
struct W<T>: destruct { x: T }
fn main[al: Alloc, pn: Panic]() -> Int {
    let o = Has(S { q: pool[al]() });
    let g = match &mut o { Has(t) => gen_new(t.q, N { v: 1 }), Not => loop { () } };
    match &mut o { Has(t) => { for i in 0..100 { let h = gen_new(t.q, N { v: i }); } }, Not => () };
    let x = gen_get[pn](g).v;
    match o { Has(t) => { destroy t }, Not => () };
    x
}
