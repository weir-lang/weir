// corpus.md §5.V A-generic-destroy-scope-cap ✅ R-DropRow
// Bare `destroy x` for `x: T` where `T: drops {lg, f}` resolves `lg` and `f` from the enclosing generic function's capability scope, including `f: Free` when `T` is instantiated with a `Box` in a pool region; a `destruct` wrapper with user `drop` glue that consumes a linear field `Option<Tok>` is itself `destruct` (`Index::destr_in`). `kill_bare`'s `alloc: Alloc` is declared before `f`, so `f` is the innermost capability serving `_` that frees and the box is reclaimed through `PoolFree` (`free` event); declared after it, `alloc` would free the box instead, which the bound does not name (R-generic-destroy-scope-cap-alloc-after, decision 1490).
//~ OUTCOME value ()
//~ TRACE lg, free, consumed
effect Lg { tail op log(m: Str) -> Unit; }
handler HLg for Lg { tail log(m: Str) { event(m) } }
handler Pool[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
handler PoolFree[a: Alloc] for Free region a { tail free(p: Mem[_]) { discard p; event("free") } }
struct P: forget { x: Int }
struct G: destruct { b: Box[home] P } drop[l: Lg] { l.log("lg") }
struct Tok: linear { x: Int }
fn eat(o: Option<Tok>) -> Unit {
    match o {
        Some(t) => { discard t; event("consumed") },
        None => ()
    }
}
struct ConsumeWrap<T: copy>: destruct { v: Option<Tok>, x: T } drop {
    let v = self.v;
    eat(v)
}
struct HomedHold<T>: destruct { r: Ref[home] P, v: T }
struct HomedExplicit<T>: destruct { r: Ref[home] P, v: T }
fn kill_bare<T: drops {lg, f}>[lg: Lg, alloc: Alloc, f: Free](x: T) -> Unit {
    let a = arena[alloc]();
    let r = alloc_ref(a, P { x: 1 });
    let hh = HomedHold<Int> { r: r, v: 0 };
    destroy hh;
    destroy x
}
fn run[a: Alloc {alloc: tail}, f: Free {free: tail}, lg: Lg {log: tail}]() -> Unit {
    let b = new[a] P { x: 1 };
    let g = G { b: b };
    kill_bare<G[_]>[lg, a, f](g)
}
fn main[al: Alloc]() -> Unit {
    with p = Pool[al] {
        with pf = PoolFree[p] {
            with lg = HLg {
                run[p, pf, lg]();
                let w = ConsumeWrap<Int> { v: Some<Tok>(Tok { x: 1 }), x: 0 };
                destroy w
            }
        }
    }
}
