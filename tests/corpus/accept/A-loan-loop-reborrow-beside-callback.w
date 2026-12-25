// corpus.md §5.K.207 A-loan-loop-reborrow-beside-callback ✅ R-Loan: in a loop, a reborrow of an `&mut` parameter goes to a callee beside a callback parameter, turn after turn: what the callee may keep of the callback, no later turn finds in `*s`
// The shape of a sort by a comparison. Value 3.
//~ OUTCOME value 3
fn put<T>(s: &mut Slice T, less: fn(&T, &T) -> Bool) -> Unit { () }
fn sort<T>(s: &mut Slice T, less: fn(&T, &T) -> Bool) -> Unit { for k in 0usize..2usize { put<T>(&mut *s, less) } }
fn main() -> Int {
    let xs = array_repeat(3, 2);
    sort<Int>(array_view_mut(&mut xs), |a: &Int, b: &Int| -> Bool { *a < *b });
    array_get(&xs, 1usize)
}
