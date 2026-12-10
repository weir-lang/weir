// corpus.md §5.L.4 R-owner-ctor-cap-destroyed ❌ R-Owner, R-Escape

// The constructor argument destroys `a` after `a.alloc` was given to the handler; performing on it then depends on the released region (region-liveness monitor). The constructor argument destroys `a` after `a.alloc` was given to the handler, whose clause allocates through it.
//~ ERROR R-Escape @13
//~ ERROR R-Owner @13
//~ UNCHECKED violation region-liveness
effect Mk { tail op mk(n: Int) -> Int; }
struct P: forget { x: Int }
handler H[al: Alloc](z: Int) for Mk { tail mk(n: Int) { let b = new[al] P { x: n }; let v = b.x; forget b; v } }
fn main[al_b: Alloc]() -> Int {
    let a = arena[al_b]();
    with a {
        with h = H[a.alloc]({ destroy a; 1 }) { h.mk(1) }
    }
}
//| with h = H[a.alloc]({ destroy a; 1 }) { h.mk(1) }
