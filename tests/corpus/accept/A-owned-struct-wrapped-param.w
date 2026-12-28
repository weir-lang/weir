// corpus.md §5.K.4 A-owned-struct-wrapped-param ✅ R-Escape: the neighbours of R-owned-struct-wrapped-home-store and -emptied-alias: a `Ref` taken out of the struct in a parameter's `Option` or `Box` is used while the parameter lives, beside a panic, and the parameter is emptied and moved once nothing uses the `Ref`
//~ OUTCOME value 11
struct P: forget copy { x: Int, next: Option<Ref[home] P> }
struct WA: forget { r: Ref[home] P, a: Arena }
fn sum<r: region>(o: Option<WA[r]>) -> Int {
    let n = match &o { Some(w) => Some<Ref[r] P>((*w).r), None => None<Ref[r] P> };
    let t = 0;
    loop { match n { Some(p) => { t = t +% (*p).x; n = (*p).next }, None => { break } } };
    t
}
fn boxed<r: region>[fr: Free[heap], pn: Panic](b: Box[heap] WA[r], k: Int) -> Int {
    if k == 0 { pn.panic("zero") } else { () };
    let z = (*b).r; let n = (*z).x; destroy[fr] b; n
}
fn taken<r: region>(o: Option<WA[r]>) -> Option<WA[r]> { let g = replace(&mut o, None<WA[r]>); o = None<WA[r]>; let u = g; u }
fn main[al: Alloc, pn: Panic]() -> Int {
    let a = arena[al](); let r = alloc_ref(a, P { x: 2, next: None<Ref[a] P> });
    let s = alloc_ref(a, P { x: 3, next: Some<Ref[a] P>(r) });
    let n = sum(taken(Some<WA[a]>(WA { r: s, a: a })));
    let b = arena[al](); let t = alloc_ref(b, P { x: 6, next: None<Ref[b] P> });
    n +% boxed[al, pn](new[al] (WA { r: t, a: b }), 1)
}
