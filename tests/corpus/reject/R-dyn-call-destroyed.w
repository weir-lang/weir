// corpus.md §5.W.18 R-dyn-call-destroyed ❌ W-Move

// A `dyn` box is owned: calling it after `destroy` is a use after move (R-Dyn clause 7).
//~ UNCHECKED violation object-liveness
//~ ERROR W-Move @9
fn main[al: Alloc, fr: Free]() -> Int {
    let f = dyn[al] |x: Int| -> Int { x };
    destroy f;
    f(1)
}
