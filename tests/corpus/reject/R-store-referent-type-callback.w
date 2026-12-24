// corpus.md §5.K.184 R-store-referent-type-callback ❌ R-Store, W-ClosureBorrow: the boundary of A-store-referent-type-apart, the store made by a closure handed on as a callback, which stores no borrow outside its locals
// The call itself writes nothing back (clause 8), so the literal is what is refused.
//~ ERROR R-Store @11
//~ ERROR W-ClosureBorrow @11
//~ UNCHECKED violation borrow-liveness
struct Tok: forget { b: Bool, x: Int }
struct P: forget { src: &Bool, n: Int }
fn touch(p: &mut P, t: &Tok, f: fn(&mut P, &Tok) -> Unit) -> Unit { f(p, t) }
fn go(p: &mut P) -> Unit {
    let t = Tok { b: false, x: 4 };
    touch(p, &t, |q: &mut P, u: &Tok| -> Unit { (*q).src = &(*u).b });
}
fn main() -> Int {
    let z = true;
    let p = P { src: &z, n: 0 };
    go(&mut p);
    if *p.src { 1 } else { 0 }
}
