// corpus.md §5.K.208 R-residual-a-lock-within-a-limit-that-names-nothing ❌ R-Residual: the limit grants neither `Lock` nor the wait; the callback itself does nothing
// Found by breaking the self-hosted check: with a mutant of `finds` (extent.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Residual @9
//~ UNCHECKED violation effect-row
struct D: destruct { n: Int }
limit soft = names only {} ground {};
fn main[lk: Lock]() -> Int {
    let m = mutex<Option<D>>(Some<D>(D { n: 1 }));
    within soft { lk.with_lock(&m, |x: &mut Option<D>| -> Unit {}) };
    0
}
