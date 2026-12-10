// corpus.md §5.L.4 R-owner-cap-arg-destroyed ❌ R-Owner

// The argument destroys `a` after `a.alloc` was resolved for the call (region-liveness monitor). The argument destroys `a` after `a.alloc` was resolved for the call; `work` then allocates through it.
//~ ERROR R-Owner @10
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn work[al: Alloc](n: Int) -> Int { let b = new[al] P { x: n }; let v = b.x; forget b; v }
fn main[al_b: Alloc]() -> Int {
    let a = arena[al_b]();
    with a { work[a.alloc]({ destroy a; 1 }) }
}
//| with a { work[a.alloc]({ destroy a; 1 }) }
