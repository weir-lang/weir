// corpus.md §5.K.196 R-mut-gate-array-view-mut-shared ❌ W-Type: `array_view_mut(&a)` hands a shared borrow where the writable view takes `&mut Array[n] T`
// (kills `src/check/array.rs:228:36: replace match guard m.is_mut() || !writes with true in Checker<'p>::array_operand`, as of b3dd1345, under which the shared borrow was viewed as `&mut Slice` and the program accepted) Unchecked, the run writes through the view.
//~ ERROR W-Type @6
fn main() -> Int {
    let a = [1, 2];
    let v = array_view_mut(&a);
    0
}
