// corpus.md §5.K.184 R-store-referent-type-behind ❌ R-Store clause 4: the boundary of A-store-referent-type-apart, a borrow read out of a borrowed holder
// `H` itself is nothing `P` can point to, and `*p` gains the storage `h.g` lends all the same.
//~ ERROR R-Store @11
//~ UNCHECKED violation borrow-liveness
struct H: forget { g: &Bool }
struct P: forget { src: &Bool, n: Int }
fn touch(p: &mut P, h: &H) -> Unit { (*p).src = (*h).g; }
fn go(p: &mut P) -> Unit {
    let b = false;
    let h = H { g: &b };
    touch(p, &h);
}
fn main() -> Int {
    let z = true;
    let p = P { src: &z, n: 0 };
    go(&mut p);
    if *p.src { 1 } else { 0 }
}
