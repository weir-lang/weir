// corpus.md §5.K.150 R-generic-destroy-scope-cap-alloc-after ❌ R-DropRow, R-UnusedCap: `T: drops {lg, f}` with an `Alloc` declared after `f`: the `Alloc` would free `T`'s box
// A-generic-destroy-scope-cap's `kill_bare` with `alloc: Alloc` declared after `f`: the innermost capability that frees in `_` is `alloc`, so the run reclaims `G`'s box through `Pool`, which `T: drops {lg, f}` does not name, while the call checked the destruction against `f` (decision 1490, a precision loss: was the accept case's shape since decision 637; `Free`'s `free` is `tail` whoever serves it, and the run is clean).
//~ ERROR R-DropRow @12
//~ ERROR R-UnusedCap @11
effect Lg { tail op log(m: Str) -> Unit; }
handler HLg for Lg { tail log(m: Str) { event(m) } }
handler Pool[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
handler PoolFree[a: Alloc] for Free region a { tail free(p: Mem[_]) { discard p; event("free") } }
struct P: forget { x: Int }
struct G: destruct { b: Box[home] P } drop[l: Lg] { l.log("lg") }
fn kill_bare<T: drops {lg, f}>[lg: Lg, f: Free, alloc: Alloc](x: T) -> Unit {
    destroy x
}
fn run[a: Alloc {alloc: tail}, f: Free {free: tail}, lg: Lg {log: tail}]() -> Unit {
    let b = new[a] P { x: 1 };
    let g = G { b: b };
    kill_bare<G[_]>[lg, f, a](g)
}
fn main[al: Alloc]() -> Unit {
    with p = Pool[al] {
        with pf = PoolFree[p] {
            with lg = HLg {
                run[p, pf, lg]()
            }
        }
    }
}
