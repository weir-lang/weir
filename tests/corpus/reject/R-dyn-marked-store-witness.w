// corpus.md §5.W.18 R-dyn-marked-store-witness ❌ R-Store: R-dyn-owned-captures-borrow with the box marked `&`: the capture is admitted, and the store through `s` is what R-Store clause 1 refuses (decision 9955)
// Run without the checker, `main` calls the box after `fill`'s `x` died.
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
struct S: destruct { f: Box[heap] dyn & fn(Int) -> Int }
fn fill[al: Alloc[heap], fr: Free[heap]](s: &mut S) -> Unit {
    let x = 1;
    let p = &x;
    let old = replace(&mut s.f, dyn[al] & |y: Int| -> Int { y +% *p });
    destroy[fr] old;
}
fn main[al: Alloc, fr: Free]() -> Int {
    let s = S { f: dyn[al] & |y: Int| -> Int { y } };
    fill[al, fr](&mut s);
    let g = &s.f;
    let v = g(1);
    destroy[fr] s;
    v
}
