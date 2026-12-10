// corpus.md §5.S.4 A-loan-shared-field-mutex-one-arg ✅ value 0: R-loan-shared-ends-mut-mutex-one-arg's neighbour, the shared borrow of a distinct field (decision 7200)
// Differs from R-loan-shared-ends-mut-mutex-one-arg in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 0
struct P: forget { x: Int, y: Int }
struct S2: forget { r: &mut Int }
struct H: destruct { m: Mutex[S2], a: &Int }
fn g[l: Lock](h: &H) -> Int {
    l.with_lock(&(*h).m, |p: &mut S2| -> Unit { *p.r = 5 });
    *(*h).a
}
fn main[l: Lock]() -> Int {
    let n = P { x: 0, y: 0 };
    let m = &mut n.x;
    let w = &n.y;
    let h = H { m: mutex(S2 { r: m }), a: w };
    let x = g[l](&h);
    destroy h;
    x
}
