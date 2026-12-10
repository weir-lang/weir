// corpus.md §5.K.7 R-owner-destroy-in-activation ❌ R-Owner

// `with a { destroy a; work[a.alloc](1) }` (object-liveness monitor). `a` is destroyed inside its own activation; `a.alloc` names no live region.
//~ ERROR R-Owner @10
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
fn work[al: Alloc](n: Int) -> Int { let b = new[al] P { x: n }; let v = b.x; forget b; v }
fn main[al_b: Alloc]() -> Int {
    let a = arena[al_b]();
    with a { destroy a; work[a.alloc](1) }
}
