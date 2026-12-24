// corpus.md §5.K.184 R-store-referent-type-direct ❌ R-Store clause 4: the boundary of A-store-referent-type-apart, a callee that stores a borrow of a `Bool` part of what it is handed
// `&(*t).b` fits `p.src`, so `*p` gains the loan of `t`, which `go` ends.
//~ ERROR R-Store @10
//~ UNCHECKED violation borrow-liveness
struct Tok: forget { b: Bool, x: Int }
struct P: forget { src: &Bool, n: Int }
fn touch(p: &mut P, t: &Tok) -> Unit { (*p).src = &(*t).b; }
fn go(p: &mut P) -> Unit {
    let t = Tok { b: false, x: 4 };
    touch(p, &t);
}
fn main() -> Int {
    let z = true;
    let p = P { src: &z, n: 0 };
    go(&mut p);
    if *p.src { 1 } else { 0 }
}
