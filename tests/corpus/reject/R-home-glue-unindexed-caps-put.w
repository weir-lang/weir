// corpus.md §5.K.6 R-home-glue-unindexed-caps-put ❌ R-Home: R-home-glue-unindexed-caps with the glue storing an arena box into a handler that keeps it past `destroy a`, at a `destroy`, a pool's release and an `Rc`'s last drop
// Decision 2903 (hole). `drop[m: Mk, p: Put]`'s `m` (the arena's) and `p` (holding boxes of the caller's `_`) both serve the glue's `_`, which the destroy site resolved separately; now R-Home at each glue instance. Unchecked, the arena is released with the box live in `p`'s state.
//~ ERROR R-Home @20
//~ ERROR R-Home @28
//~ ERROR R-Home @36
//~ UNCHECKED violation region-identity
struct I: forget { n: Int }
effect Mk { tail op mk() -> Box[_] I; }
handler HM[a: Alloc] for Mk region a { tail mk() { new[a] I { n: 7 } } }
effect Put { tail op put(x: Box[_] I) -> Unit; tail op get() -> Int; }
handler H[fr: Free](mut k: Option<Box[_] I>) for Put {
    tail put(x: Box[_] I) { let o = replace(&mut self.k, Some<Box[_] I>(x)); match o { Some(b) => destroy[fr] b, None => () } }
    tail get() { match &self.k { Some(r) => r.n, None => 0 } }
    finally { let o = self.k; match o { Some(b) => destroy[fr] b, None => () } }
}
struct G: destruct { n: Int } drop[m: Mk, p: Put] { p.put(m.mk()) }
fn destroyed[al: Alloc, fr: Free]() -> Int {
    with p = H[fr](None<Box[_] I>) {
        let a = arena[al]();
        with a { with m = HM[a.alloc] { let g = G { n: 1 }; destroy g } };
        destroy a;
        p.get()
    }
}
fn pooled[al: Alloc, fr: Free]() -> Int {
    with p = H[fr](None<Box[_] I>) {
        let a = arena[al]();
        with a { with m = HM[a.alloc] { let q = pool[al](); let h = gen_new(q, G { n: 1 }); destroy q } };
        destroy a;
        p.get()
    }
}
fn counted[al: Alloc, fr: Free]() -> Int {
    with p = H[fr](None<Box[_] I>) {
        let a = arena[al]();
        with a { with m = HM[a.alloc] { let g = rc[al](G { n: 1 }); destroy g } };
        destroy a;
        p.get()
    }
}
fn main[al: Alloc, fr: Free]() -> Int { destroyed[al, fr]() +% pooled[al, fr]() +% counted[al, fr]() }
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
