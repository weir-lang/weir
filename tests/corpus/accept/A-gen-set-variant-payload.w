// corpus.md §5.D.1 A-gen-set-variant-payload ✅ `gen_set` replaces a payload-less variant (`None<Int>`) with one carrying a payload (`Some<Int>(5)`) and returns the old value
// Decision 2947 (interpreter bug, not a hole). The checker accepted this program, but a whole replacement visits the slots of both layouts, and reading a payload slot the old variant lacks indexed past its fields and panicked the interpreter; such a slot now holds nothing yet (value 0).
//~ OUTCOME value 0
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let n = gen_new(q, None<Int>);
    let old = gen_set[pn](n, Some<Int>(5));
    destroy q;
    0
}
