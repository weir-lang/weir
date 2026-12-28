// corpus.md §5.K R-escape-overwritten-owner-drew-on-one-that-ended ❌ R-Escape: `k = None` ends the arena that `k` held, whose storage came of `a`, and `a` has ended
//~ ERROR R-Escape @9
//~ UNCHECKED violation region-liveness
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let k = None<Arena>();
    with a { let b = arena[a.alloc](); let r = alloc_ref(b, 1); k = Some<Arena>(b) };
    destroy a;
    k = None<Arena>();
    2
}
