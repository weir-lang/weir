// corpus.md §5.W.14 A-int-div-caught ✅ R-PanicSite
// `Int` division traps like the fixed-width forms (decision 445): a zero divisor under `CatchPanic` raises `division by zero`, which the handler turns into `0`; `div[pn]` and `rem[pn]` on a nonzero divisor give `3` and `2`.
//~ OUTCOME value 230
//~ TRACE zero, division by zero
handler CatchPanic for Panic {
    raise panic(m: Str) { event(m); 0 }
}
fn main[pn: Panic]() -> Int {
    let zero: Int = 0;
    let a = with p = CatchPanic { event("zero"); div[p](10, zero) };
    let b = div[pn](17, 5);
    let c = rem[pn](17, 5);
    a +% b *% 10 +% c *% 100
}
