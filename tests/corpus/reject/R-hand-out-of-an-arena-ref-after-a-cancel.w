// corpus.md §5.K.208 R-hand-out-of-an-arena-ref-after-a-cancel ❌ R-HandOut, R-Escape: the clause answers with a `Ref` into the arena it was given, which it destroys at its end; the caller has no name for that region
// Found by breaking the self-hosted check: with a mutant of `clause` (install.weir) it told otherwise, and no other case showed it.
// The arena holds a `u32` so that the case lies outside Kernel W, where `KW.check` refuses it too, with W-Type at the `with` and without the release's R-Escape.
//~ ERROR R-Escape @12
//~ ERROR R-HandOut @12
//~ ERROR R-Escape @13
//~ UNCHECKED outcome
effect Park { once op park(a: Arena) -> Unit; }
handler H for Park {
    once park(a: Arena) cont k {
        cancel k;
        let z: u32 = 0; alloc_ref(a, z)
    }
}
fn main[al: Alloc]() -> Int {
    let r = with b = H {
        b.park(arena[al]());
    };
    0
}
