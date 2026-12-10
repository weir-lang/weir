// corpus.md §5.S.2 R-handle-mut-field-loop-arc-par ❌ W-Type: `par` branches each hand `go<S>(&*b)` an `Arc` clone's payload, whose field loop writes `&mut y.[f]` (HuntK HOLE-1, r12)
// `&mut y.[f]` through the shared `y` is W-Type (clause 15, fb60f3496); an `Arc`'s payload is shared-reached storage every clone reaches. Unchecked, data-race reports the two branches' accesses. Neighbour: A-handle-mut-field-loop-exclusive.
//~ ERROR W-Type @10
//~ UNCHECKED violation data-race
effect Poke<Self_> { tail op poke(p: &mut Self_) -> Unit; }
handler PokeI for Poke<Int> { tail poke(p: &mut Int) { *p = *p +% 1 } }
canon Poke<Int> = PokeI;
struct S: forget { v: Int }
fn go<T: reflect struct(Poke)>(y: &T) -> Unit {
    comptime for f in fields<T>() { with h = canon Poke<f> { h.poke(&mut y.[f]) }; };
}
effect E { tail op get() -> Int; }
handler C[th: Threads, al: Alloc, fr: Free] for E shared cross {
    tail get() { 0 }
    finally {
        let r = arc[al](S { v: 1 });
        par[th] i in 0..2 { let b = arc_clone(&r); go<S>(&*b); destroy b };
        destroy r
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.get() } }
