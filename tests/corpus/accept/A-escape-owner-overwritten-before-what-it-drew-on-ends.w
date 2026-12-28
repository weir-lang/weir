// corpus.md §5.K A-escape-owner-overwritten-before-what-it-drew-on-ends ✅ `k = None` ends the arena that `k` held while `a`, which its storage came of, is there
//~ OUTCOME value 2
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let k = None<Arena>();
    with a { let b = arena[a.alloc](); let r = alloc_ref(b, 1); k = Some<Arena>(b) };
    k = None<Arena>();
    destroy a;
    2
}
