// corpus.md §5.W.18 A-dyn-counter ✅ R-Dyn: a `dyn mut` counter factory returns its closure; each call writes the box's own copy of `n` (value 23)

// Rust's `fn counter(start) -> Box<dyn FnMut() -> i64>` (advrev2 i13_factory): `n` is copied into the box, a `mut` closure writes its environment, and calls of the box itself may (R-Dyn clauses 3 and 8).
//~ OUTCOME value 23
fn counter[al: Alloc](start: Int) -> Box[_] dyn mut fn() -> Int {
    let n = start;
    dyn[al] mut || -> Int { n = n +% 1; n }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let c = counter[al](10);
    let a = c();
    let b = c();
    destroy c;
    a +% b
}
