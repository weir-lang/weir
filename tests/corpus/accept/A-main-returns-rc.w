// corpus.md §5.K.30 A-main-returns-rc ✅ R-RegionRef: `main` returns an `Rc` cell, which the root then owns
// The end-of-run sweep skips what `main`'s value owns (decision 335), an `Rc` cell included (mutation fuzzer, decision 436).
//~ OUTCOME value <rc>
fn main[alloc: Alloc, fr: Free]() -> Rc[_] Int {
    {
        let x = 1;
        let c = rc[alloc](x);
        destroy c;
        rc[alloc](x)
    }
}
