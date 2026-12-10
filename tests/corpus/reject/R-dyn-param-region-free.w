// corpus.md §5.K.50 R-dyn-param-region-free ❌ R-DropRow: destroying a `dyn` box frees its block in its region, so a function with no `Free` of that region cannot
// (kills `src/check/drops.rs:210:13: delete match arm Ty::Dyn(r, ..) in Checker<'p>::drop_row_in`) As for `Box[r] T` (R-Dyn). Static only.
//~ ERROR R-DropRow @4
fn kill<r: region>(d: Box[r] dyn fn(Int) -> Int) -> Unit { destroy d }
fn main() -> Unit { () }
