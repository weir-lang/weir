// corpus.md §5.K.5 R-owner-closure-capture ❌ R-Escape

// `f` captures `l` by reference, so calling `f` depends on `a`.
//~ ERROR R-Escape @11
//~ ERROR R-Escape @13
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let l = alloc_ref(a, P { x: 1 });
    let f = || -> Int { l.x };
    destroy a;
    f()
}
//| let f = || -> Int { l.x }; destroy a; f()
