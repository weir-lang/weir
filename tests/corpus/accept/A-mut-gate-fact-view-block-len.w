// corpus.md §5.K.196 A-mut-gate-fact-view-block-len ✅ R-EntryFact: `let s = { array_view(&a) };` binds `s.len == 4` as `let s = array_view(&a);` does: a block whose tail is the view has the view's length, so `slice_get(s, 3usize)` meets `i < s.len` (R-Array)
// (kills `src/check/facts.rs:2914:13: delete match arm ExprKind::Block(b) in Checker<'p>::view_len`, as of b3dd1345, under which the block gave no length and the call was R-EntryFact) Value 4.
//~ OUTCOME value 4
use std::slice::{index as slice_get};
fn main() -> Int {
    let a = [1, 2, 3, 4];
    let s = { array_view(&a) };
    slice_get<Int>(s, 3usize)
}
