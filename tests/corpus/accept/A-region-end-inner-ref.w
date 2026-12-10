// corpus.md §5.K.15 A-region-end-inner-ref ✅ The block's own `x: Ref[b] P` ends with region `b`

// The outer `x` named later is a different local, and the block's own locals are not `outlives_region`'s to judge. (kills `src/check/block.rs:303:53: replace || with &&`)
//~ OUTCOME value 2
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let x = 2;
    {
        let b = arena[al]();
        let x = alloc_ref(b, P { x: 1 });
        x.x
    };
    x
}
//| let x = 2; { let b = arena(); let x = alloc_ref(b, P { x: 1 }); x.x }; x
