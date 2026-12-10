// corpus.md §5.K.5 R-owner-destroyed-ref ❌ R-Escape

// `l: Ref[a] P` is read after `destroy a` (region-liveness monitor).
//~ ERROR R-Escape @11
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let l = alloc_ref(a, P { x: 1 });
    destroy a;
    l.x
}
//| let l = alloc_ref(a, P { x: 1 }); destroy a; l.x
