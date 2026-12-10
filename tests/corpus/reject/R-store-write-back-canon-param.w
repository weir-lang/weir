// corpus.md §5.K.184 R-store-write-back-canon-param ❌ R-Escape: the boundary of A-store-write-back-opaque-param at a type parameter bounded `canon(…)`, whose canonical handler sees it concretely
// Decision 1840: `sneaky<T: canon(Stash)>(x: T, r: &Int)` installs `canon Stash<T>`, and at `T = &mut &Int` the canonical handler `StashRef` stores `r` through `x` (its `keep` parameter), so `x` is a holder of what the call hands, as a capability naming `T` makes it: `q` holds a borrow of `z` past its block (borrow-liveness monitor). Found by review before 1840 landed: its first form erased every type parameter no capability names.
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
effect Stash<S> { tail op stash(x: S, r: keep &Int) -> Unit; }
handler StashRef for Stash<&mut &Int> { tail stash(x: &mut &Int, r: &Int) { *x = r } }
canon Stash<&mut &Int> = StashRef;
fn sneaky<T: canon(Stash) forget>(x: T, r: &Int) -> Unit { with h = canon Stash<T> { h.stash(x, r) } }
fn main() -> Int {
    let y = 1;
    let q = &y;
    { let z = 5; sneaky<&mut &Int>(&mut q, &z) };
    *q
}
