// corpus.md §5.K.7 R-owner-reassign ❌ W-Type

// `a = b` would make `a` name a region released at the end of the inner block, reviving `free`/`get` evidence (region-liveness monitor). An owner names one region for its whole scope; re-pointing `a` would revive evidence for a released region.
//~ ERROR W-Type @10
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, P { x: 1 });
    { let b = arena[al](); a = b; () };
    p.x
}
//| let a = arena(); let p = alloc_ref(a, P { x: 1 });
//| { let b = arena(); a = b; () };
//| p.x
