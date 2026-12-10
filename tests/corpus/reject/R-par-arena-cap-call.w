// corpus.md §5.K.100 R-par-arena-cap-call ❌ R-Par: two `par` branches hand the arena's `alloc` to a function that boxes through it
// `g` sees an `Alloc` parameter, whose writes the code supplying it charges at the call: an owner's `alloc` capability, which no binding holds, is charged where it is used, the call (decision 774).
//~ ERROR R-Par @12
//~ UNCHECKED violation data-race
effect E { tail op get() -> Int; }
struct B: forget { v: Int }
fn g[c: Alloc](i: Int) -> Unit { let b = new[c] B { v: i }; destroy[c] b }
handler C[th: Threads, al: Alloc] for E shared cross {
    tail get() { 0 }
    finally {
        let a = arena[al]();
        with a { par[th] i in 0..2 { g[a.alloc](i) } };
        destroy a
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.get() } }
