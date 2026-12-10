// corpus.md §5.K.6 A-home-glue-unindexed-caps ✅ R-home-glue-unindexed-caps's neighbour: the glue's capabilities resolve to one region
// Decision 2903. In `destroyed` the glue's `Mk` and `Free` serve one region; in `put` `m` makes boxes in the root's region, where `p` frees them (value 8).
//~ OUTCOME value 8
struct I: forget { n: Int }
effect Mk { tail op mk() -> Box[_] I; }
handler HM[a: Alloc] for Mk region a { tail mk() { new[a] I { n: 7 } } }
effect Put { tail op put(x: Box[_] I) -> Unit; tail op get() -> Int; }
handler H[fr: Free](mut k: Option<Box[_] I>) for Put {
    tail put(x: Box[_] I) { let o = replace(&mut self.k, Some<Box[_] I>(x)); match o { Some(b) => destroy[fr] b, None => () } }
    tail get() { match &self.k { Some(r) => r.n, None => 0 } }
    finally { let o = self.k; match o { Some(b) => destroy[fr] b, None => () } }
}
struct G: destruct { n: Int } drop[m: Mk, f: Free] { let b = m.mk(); destroy[f] b }
struct P: destruct { n: Int } drop[m: Mk, p: Put] { p.put(m.mk()) }
fn destroyed[al: Alloc]() -> Int {
    with m = HM[al] {
        let a = arena[al]();
        with a { let g = G { n: 1 }; destroy g };
        destroy a;
        1
    }
}
fn put[al: Alloc, fr: Free]() -> Int {
    with p = H[fr](None<Box[_] I>) {
        let a = arena[al]();
        with a { with m = HM[al] { let g = P { n: 1 }; destroy g } };
        destroy a;
        p.get()
    }
}
fn main[al: Alloc, fr: Free]() -> Int { destroyed[al]() +% put[al, fr]() }
