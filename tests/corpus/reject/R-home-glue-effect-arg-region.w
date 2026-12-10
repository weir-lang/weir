// corpus.md §5.K.6 R-home-glue-effect-arg-region ❌ R-Home: drop glue `drop[m: Mk, p: Put<Box[_] I>]` whose capability parameter's effect argument names `_`, supplied `m` over an arena (or the root) and `p` over the site's heap (or an arena's `free`), at a `destroy`, a pool's release, a tracked arena's release, and a handler's `finally` destroying its state
// Decision 2943 (hole). The glue's `_` was instantiated through its capability parameters' regions only, not through their effect arguments, so `m` fixed `_` to `a` while `p`'s `Put<Box[_] I>` was paired with the caller's `_`: one `_`, two regions. Now the glue's `_` is instantiated through the call's routine, so `p`'s argument is held to `m`'s region. The base checker accepted every shape. Unchecked, the arena box the glue made is kept in `p` past `destroy a` (region-liveness monitor; alone, the `Fr` shapes reclaim the heap box `m` made through the arena's `Free`, and the ambient monitor finds no `Free` for the box's region).
//~ ERROR R-Home @25
//~ ERROR R-Home @29
//~ ERROR R-Home @37
//~ ERROR R-Home @45
//~ ERROR R-Home @51
//~ UNCHECKED violation region-identity
struct I: forget { n: Int }
effect Mk { tail op mk() -> Box[_] I; }
handler HM[a: Alloc] for Mk region a { tail mk() { new[a] I { n: 7 } } }
handler HMS[a: Alloc] for Mk region a shared { tail mk() { new[a] I { n: 7 } } }
effect Put<T> { tail op put(x: T) -> Unit; tail op get() -> Int; }
handler H[fr: Free](mut k: Option<Box[_] I>) for Put<Box[_] I> {
    tail put(x: Box[_] I) { let o = replace(&mut self.k, Some<Box[_] I>(x)); match o { Some(b) => destroy[fr] b, None => () } }
    tail get() { match &self.k { Some(r) => r.n, None => 0 } }
    finally { let o = self.k; match o { Some(b) => destroy[fr] b, None => () } }
}
struct G: destruct { n: Int } drop[m: Mk, p: Put<Box[_] I>] { p.put(m.mk()) }
effect Fr<T> { tail op fr(x: T) -> Unit; }
handler FrH[f: Free] for Fr<Box[_] I> shared { tail fr(x: Box[_] I) { destroy[f] x } }
struct F: destruct { n: Int } drop[m: Mk, f: Fr<Box[_] I>] { let b = m.mk(); f.fr(b) }
handler Tag[up: Free] for Free region up shared { tail free(p: Mem[_]) { event("arena"); up.free(p) } }
effect K { tail op k() -> Unit; }
handler Keep[m: Mk[heap], f: Fr<Box[_] I>](g: F) for K { tail k() { () } finally { let g = self.g; destroy g } }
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
fn tracked[al: Alloc, fr: Free]() -> Int {
    with p = H[fr](None<Box[_] I>) {
        let a = arena[al]();
        with a { with m = HM[a.alloc] { let t = tracked_arena[al](); let r = alloc_ref(t, G { n: 1 }); destroy t } };
        destroy a;
        p.get()
    }
}
fn freed[al: Alloc[heap], fr: Free]() -> Int {
    with f = FrH[fr] { with m = HMS[al] { let g = F { n: 1 }; destroy g } };
    0
}
fn held[al: Alloc[heap], fr: Free]() -> Int {
    with f = FrH[fr] { with m = HMS[al] {
        with k = Keep[m, f](F { n: 1 }) { k.k() }
    } };
    0
}
fn tagged[al: Alloc[heap]]() -> Int {
    let a = arena[al]();
    let n = with a { with t = Tag[a.free] { freed[al, t]() +% held[al, t]() } };
    destroy a;
    n
}
fn main[al: Alloc, fr: Free]() -> Int { destroyed[al, fr]() +% pooled[al, fr]() +% tracked[al, fr]() +% tagged[al]() }
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
