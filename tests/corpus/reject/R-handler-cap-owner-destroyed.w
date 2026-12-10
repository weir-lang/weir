// corpus.md §5.L.4 R-handler-cap-owner-destroyed ❌ R-Escape

// `h` was given `a.alloc`; the body destroys `a` and performs, and the clause allocates through it (region-liveness monitor).
//~ ERROR R-Escape @12
//~ UNCHECKED violation region-liveness
effect Mk { tail op mk(n: Int) -> Int; }
struct P: forget { x: Int }
handler H[al: Alloc] for Mk { tail mk(n: Int) { let b = new[al] P { x: n }; let v = b.x; forget b; v } }
fn main[al_b: Alloc]() -> Int {
    let a = arena[al_b]();
    with a {
        with h = H[a.alloc] { destroy a; h.mk(1) }
    }
}
//| with h = H[a.alloc] { destroy a; h.mk(1) }
