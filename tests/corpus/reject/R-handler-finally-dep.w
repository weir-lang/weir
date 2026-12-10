// corpus.md §5.L.4 R-handler-finally-dep ❌ R-Escape

// `finally` reads `*self.r` after the body destroyed its referent (object-liveness monitor).
//~ ERROR R-Escape @11
//~ UNCHECKED violation object-liveness
effect Get { tail op get() -> Int; }
struct P: forget { x: Int }
handler H(r: &Int) for Get { tail get() { 0 } finally { let v = *self.r; event("fin") } }
fn main[al: Alloc, fr: Free]() -> Int {
    let x = new[al] P { x: 7 };
    with h = H(&x.x) { destroy x; 0 }
}
