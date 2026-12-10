// corpus.md §5.W.18 R-dyn-moved-capture ❌ W-Move

// `f` is moved into `g` (R-Dyn clause 3): a later call of `f` is a use after move, which the object-liveness monitor catches.
//~ UNCHECKED violation object-liveness
//~ ERROR W-Move @9
fn main[al: Alloc, fr: Free]() -> Int {
    let f = dyn[al] |x: Int| -> Int { x +% 1 };
    let g = dyn[al] |x: Int| -> Int { f(x) *% 2 };
    let a = f(1);
    destroy g;
    a
}
