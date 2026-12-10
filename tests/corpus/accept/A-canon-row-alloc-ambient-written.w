// corpus.md §5.K.168 A-canon-row-alloc-ambient-written ✅ R-Canon: a canonical handler's row `Alloc` written `Alloc[_]` declares no region, and its handled type `Int` names none (value 5)
// Decision 3185 (kills `reflect.rs` `canon_row_region`'s guard `r != AMBIENT` → `true`, decision 2907): a written `_` is the unwritten region, judged by whether the handled type names `_`; the mutant took it for a declared region.
//~ OUTCOME value 5
effect Mk<Self_> { tail op mk() -> Self_ row { Alloc }; }
handler MkInt[al: Alloc[_]] for Mk<Int> { tail mk() { 5 } }
canon Mk<Int> = MkInt;
fn main[al: Alloc]() -> Int {
    with h = canon Mk<Int>[al] { h.mk() }
}
