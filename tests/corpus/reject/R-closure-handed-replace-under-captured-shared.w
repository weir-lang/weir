// corpus.md §5.W.13 R-closure-handed-replace-under-captured-shared ❌ R-Loan: a closure capturing `s = &b.x` replaces the box `b`, handed to a callback parameter
// The shared loan `s` holds is the closure's own, which handing it on kept (decision 719): `*s` read the destroyed box. Object-liveness monitor.
//~ ERROR R-Loan @11
//~ ERROR R-Loan @15
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
fn run(g: fn() -> Unit) -> Unit { g() }
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let s = &b.x;
    let f = || -> Unit {
        let t = &s;
        let m = replace(&mut b, new[a] P { x: 2 }); destroy m;
    };
    run(f);
    let v = *s;
    destroy b;
    v
}
