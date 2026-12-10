// corpus.md §5.V R-closure-store-borrow-arg ❌ W-ClosureBorrow, R-Escape
// A closure hands its `&mut Option<&Int>` parameter to `put`, which may store a borrow into what it points at: storage the closure does not own (W-ClosureBorrow), here a borrow of a local that dies with the closure (R-Escape). The pointee-typed referent of decision 234 still carries a borrow.
//~ ERROR R-Escape @8
//~ ERROR W-ClosureBorrow @8
fn put(t: &mut Option<&Int>, x: &Int) -> Unit { *t = Some<&Int>(x) }
fn main() -> Int {
    let slot = None<&Int>;
    let f = |t: &mut Option<&Int>| -> Unit { let y = 1; put(t, &y) };
    f(&mut slot);
    0
}
