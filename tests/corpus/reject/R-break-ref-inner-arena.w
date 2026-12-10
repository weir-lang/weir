// corpus.md §5.U R-break-ref-inner-arena ❌ R-Escape
//~ ERROR R-Escape @8
//~ UNCHECKED violation region-liveness

// `break r` carries `Ref[a] P` out of the loop block that owns `a`; the exit runs the block's tail region check (R-Escape) and releases `a`, so reading `p.x` trips region-liveness.
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let p = loop { let a = arena[al](); let r = alloc_ref(a, P { x: 7 }); break r };
    p.x
}
