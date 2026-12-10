// corpus.md §5.K.6 R-home-glue-unindexed-caps ❌ R-Home: drop glue `drop[m: Mk, f: Free]` whose capability parameters name no region, supplied `m` over the root and `f` the arena's `free` at a `destroy`, and `m` over the handler's `_` and `f` over its region `r` at a handler's `finally` destroying its state
// Decision 2903 (hole). The glue's capability parameters naming no region all serve the glue's `_`, as a call fixes `_` once, but each was resolved separately at the destroy site. Now R-Home at each glue instance, the one in `Keep`'s `finally` included, whose `f: Free[r]` names another region than `m`'s `_`. Unchecked, the glue frees the root's box with only the arena's `Free` (ambient monitor).
//~ ERROR R-Home @12
//~ ERROR R-Home @16
//~ UNCHECKED violation ambient
struct I: forget { n: Int }
effect Mk { tail op mk() -> Box[_] I; }
handler HM[a: Alloc] for Mk region a shared { tail mk() { new[a] I { n: 1 } } }
handler Tag[up: Free] for Free region up shared { tail free(p: Mem[_]) { event("arena"); up.free(p) } }
struct G: destruct { n: Int } drop[m: Mk, f: Free] { let b = m.mk(); destroy[f] b }
effect K { tail op k() -> Unit; }
handler Keep<r: region>[m: Mk, f: Free[r]](g: G) for K { tail k() { () } finally { let g = self.g; destroy g } }
fn destroyed[al: Alloc]() -> Int {
    with m = HM[al] {
        let a = arena[al]();
        with a { with t = Tag[a.free] { let g = G { n: 1 }; destroy g } };
        destroy a;
        0
    }
}
fn held[al: Alloc]() -> Int {
    let a = arena[al]();
    with m = HM[al] {
        with a {
            with t = Tag[a.free] {
                with k = Keep[m, t](G { n: 1 }) { k.k() }
            }
        }
    };
    destroy a;
    0
}
fn main[al: Alloc]() -> Int { destroyed[al]() +% held[al]() }
