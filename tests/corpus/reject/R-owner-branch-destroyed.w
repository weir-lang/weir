// corpus.md §5.K.5 R-owner-branch-destroyed ❌ R-Escape

// `a` is destroyed on one path into `l.x`.
//~ ERROR R-Escape @11
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let l = alloc_ref(a, P { x: 1 });
    if true { destroy a } else { () };
    l.x
}
//| if true { destroy a } else { () }; l.x
