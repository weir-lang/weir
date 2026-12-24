// corpus.md §5.K.184 R-store-referent-type-part ❌ R-Store clause 4: the boundary of A-store-referent-type-apart, handed a borrow of the part itself, `&t.b`
// The loan's place is `t.b`, in storage a `&Bool` may point into.
//~ ERROR R-Store @10
//~ UNCHECKED violation borrow-liveness
struct Tok: forget { b: Bool, x: Int }
struct P: forget { src: &Bool, n: Int }
fn touch(p: &mut P, b: &Bool) -> Unit { (*p).src = b; }
fn go(p: &mut P) -> Unit {
    let t = Tok { b: false, x: 4 };
    touch(p, &t.b);
}
fn main() -> Int {
    let z = true;
    let p = P { src: &z, n: 0 };
    go(&mut p);
    if *p.src { 1 } else { 0 }
}
