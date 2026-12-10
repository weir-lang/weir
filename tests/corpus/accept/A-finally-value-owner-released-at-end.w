// corpus.md §5.K.60 A-finally-value-owner-released-at-end ✅ R-Owner: a `finally` whose value is an arena owner releases it at the end of the `finally`
// The `finally` block's value is dropped where the block ends, so the arena it creates is released there (R-Owner clause 10). The control-conformance oracle reads that release at the block's end; a run that could not name the site would be an unsited step (decision 721; kills `finally_end -> None`). Trace `fin`.
//~ OUTCOME value 1
//~ TRACE fin
effect E { tail op get() -> Int; }
handler H[al: Alloc] for E {
    tail get() { 1 }
    finally { event("fin"); arena[al]() }
}
fn main[al: Alloc]() -> Int {
    with h = H[al] { h.get() }
}
