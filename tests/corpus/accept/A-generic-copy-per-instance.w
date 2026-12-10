// corpus.md §5.V A-generic-copy-per-instance ✅ R-Kinds clause 5: a `copy` generic struct is bitcopy exactly at the instances whose bare type-parameter fields' arguments are, as a `copy` enum is, so one declaration serves both a copied `Two<Int, Bool>` and a moved `Two<Box[heap] P, Int>`
// `a` is copied into `b` and both are read; `c` holds a box, so `d = c` moves it, and `d` is taken apart to free the box. 1 + 1 + 40.
//~ OUTCOME value 42
struct P: forget { x: Int }
struct Two<A: linear, B: linear>: forget copy { x: A, y: B }
fn main[al: Alloc, f: Free]() -> Int {
    let a = Two<Int, Bool> { x: 1, y: true };
    let b = a;
    let c = Two<Box[heap] P, Int> { x: new[al] P { x: 40 }, y: 0 };
    let d = c;
    let n = match d { Two(bx, y) => { let v = (*bx).x; destroy[f] bx; v +% y } };
    a.x +% b.x +% n
}
//| let a = (1, true); let b = a; let c = (Box::new(P { x: 40 }), 0); let d = c;
