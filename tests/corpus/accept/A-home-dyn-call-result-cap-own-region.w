// corpus.md §5.K.6 A-home-dyn-call-result-cap-own-region ✅ R-home-dyn-call-result-cap-region called with `a2`'s own `alloc`, the region its type fixed
// Decision 12706. The box lies in `a2`, read after `destroy a3` and forgotten before `destroy a2`.
//~ OUTCOME value 5
struct P: forget { x: Int }
fn mk[g: Alloc]() -> Box[_] dyn fn[x: Alloc]() -> Box[_] P { dyn[g] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } } }
fn main[al: Alloc]() -> Int {
    let a2 = arena[al]();
    let a3 = arena[al]();
    let d = with a2 { mk[a2.alloc]() };
    let b2 = with a2 { d[a2.alloc]() };
    destroy a3;
    let n2 = b2.x;
    forget b2;
    forget d;
    destroy a2;
    n2
}
