// corpus.md §5.K.168 A-canon-row-alloc-pub-local ✅ R-Canon: a canonical clause calls a `pub fn helper[al: Alloc]`, whose bound takes the `pub` default's `local` dispatch, with its row `Alloc` (value 5)
// Decision 4376 (gap 4039 (c); verdict change, was R-Canon "not within the trait bound: it needs `Alloc: local`"). Dispatch says where a handler's `spawn` starts children; an allocator's clauses never schedule (R-AllocNoSuspend), so its dispatch is unobservable, and R-Bound reads `local` of an allocator as asking nothing. std's `Alloc cross` rows, written for this, are gone.
//~ OUTCOME value 5
effect Mk<Self_> { fallible op mk(__self: &Self_) -> Int row { Alloc }; }
pub fn helper[reserve al: Alloc](n: Int) -> Int { n +% 1 }
handler MkInt[al: Alloc] for Mk<Int> { fallible mk(__self: &Int) { helper[al](*__self) } }
canon Mk<Int> = MkInt;
fn main[al: Alloc]() -> Int {
    let x = 4;
    with h = canon Mk<Int>[al] { h.mk(&x) }
}
