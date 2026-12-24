// corpus.md §5.K.184 A-store-referent-type-apart ✅ R-Store clause 4: a callee handed `p: &mut P` beside `&t` stores no borrow of `t`, since `P`'s one borrow is a `&Bool` and no part of an `Int`-holding `Tok2` is a `Bool`
// The storage behind a parameter is typed by the borrow position pointing to it (clause 13), as a local is by its own type (clause 1). Read as untyped, `*p` gained every borrow handed beside it, and `go` was R-Store.
//~ OUTCOME value 4
struct Tok2: forget { x: Int }
struct P: forget { src: &Bool, n: Int }
fn touch(p: &mut P, t: &Tok2) -> Unit { (*p).n = (*t).x; }
fn go(p: &mut P) -> Unit {
    let t = Tok2 { x: 4 };
    touch(p, &t);
}
fn main() -> Int {
    let z = true;
    let p = P { src: &z, n: 0 };
    go(&mut p);
    if *p.src { p.n } else { 0 }
}
