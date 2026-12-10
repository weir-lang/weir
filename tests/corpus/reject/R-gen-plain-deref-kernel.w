// corpus.md §5.D.1 R-gen-plain-deref-kernel ❌ R-GenCheck
// `*g` on a `Gen` handle names no `Panic` capability, read or written: R-GenCheck at each, and nothing else (a node write through `*g` is not a write through a borrow, so no W-Type). `KW.check` reported W-Type for both until the R6a fragment generator found it (`placeTyR`'s and the deref assignment's `Gen` arms).
//~ ERROR R-GenCheck @8
//~ ERROR R-GenCheck @9
fn main[al: Alloc]() -> Int {
    let o = pool[al]();
    let g = gen_new(o, 1);
    let y = *g;
    *g = y +% 1;
    destroy o;
    0
}
