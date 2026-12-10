// corpus.md §5.K.14 R-join-ref-region ❌ W-Type

// Cells of different regions have no join; typed as a cell of `a`, `y` would leave the block that destroys its arena `b` (region-liveness monitor). (kills `src/check/mod.rs:151:45: replace match guard r == q with true in bound_ty`)
//~ ERROR W-Type @12
//~ UNCHECKED violation region-liveness
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let x = alloc_ref(a, 1);
    let r = {
        let b = arena[al]();
        let y = alloc_ref(b, 2);
        if coin() { x } else { y }
    };
    *r
}
//| let r = { let b = arena(); let y = alloc_ref(b, 2); if coin() { x } else { y } };
//| *r
