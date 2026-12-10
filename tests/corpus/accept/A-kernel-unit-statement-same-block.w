// corpus.md §5.K.68 A-kernel-unit-statement-same-block ✅ R-Escape: `r` and `x` are `let`s of one block with a `();` between them, so `r`, holding `&x`, ends with `x`
// A statement `()` does nothing and ends no scope: `x` and `r` end together at the block's end, so `r` holds nothing that outlives it (R-Escape clause 10). `KW.check` reads `(); e` as a block's tail, a scope of its own (decision 2380), so `weir kernel` exports a `()` statement as nothing: as the marker, it would end `x` before `r`.
//~ OUTCOME value 3
fn main() -> Int {
    let a = 2;
    let r = &a;
    ();
    let x = 3;
    r = &x;
    *r
}
