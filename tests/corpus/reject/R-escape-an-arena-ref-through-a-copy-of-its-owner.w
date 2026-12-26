// corpus.md §5.K.208 R-escape-an-arena-ref-through-a-copy-of-its-owner ❌ R-Escape: `mza2` is another name of the arena `a`, and the `Ref` it gives is handed out of the `with` that moved it in
// Found by breaking the self-hosted check: with a mutant of `kept` (expr.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Escape @9
//~ UNCHECKED outcome
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = with a {
        let mza2 = a;
        alloc_ref(mza2, 0)
    };
    0
}
