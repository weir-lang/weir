// corpus.md §5.K.6 A-home-glue-effect-arg-same-region ✅ R-home-glue-effect-arg-region's neighbour: `m` is supplied over `al`, the region `p`'s `Put<Box[_] I>` is paired with, not over the arena
// Decision 2943. Both capability parameters give the glue's `_` the caller's region, so the box `p` keeps does not depend on `a` and outlives `destroy a` (value 7).
//~ OUTCOME value 7
struct I: forget { n: Int }
effect Mk { tail op mk() -> Box[_] I; }
handler HM[a: Alloc] for Mk region a { tail mk() { new[a] I { n: 7 } } }
effect Put<T> { tail op put(x: T) -> Unit; tail op get() -> Int; }
handler H[fr: Free](mut k: Option<Box[_] I>) for Put<Box[_] I> {
    tail put(x: Box[_] I) { let o = replace(&mut self.k, Some<Box[_] I>(x)); match o { Some(b) => destroy[fr] b, None => () } }
    tail get() { match &self.k { Some(r) => r.n, None => 0 } }
    finally { let o = self.k; match o { Some(b) => destroy[fr] b, None => () } }
}
struct G: destruct { n: Int } drop[m: Mk, p: Put<Box[_] I>] { p.put(m.mk()) }
fn destroyed[al: Alloc, fr: Free]() -> Int {
    with p = H[fr](None<Box[_] I>) {
        let a = arena[al]();
        with a { with m = HM[al] { let g = G { n: 1 }; destroy g } };
        destroy a;
        p.get()
    }
}
fn main[al: Alloc, fr: Free]() -> Int { destroyed[al, fr]() }
