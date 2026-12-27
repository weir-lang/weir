// corpus.md §5.K.207 R-loan-lock-past-handle-keeps ❌ R-Loan: a borrow that a lock's callback stores in a mutex of an arena is held past the lock
// What names the region has what is stored there, as after `alloc_ref` (decision 16712).
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
fn main[al: Alloc, lk: Lock]() -> Int {
    let x = 5;
    let z = 1;
    let a = arena[al]();
    let c = alloc_ref(a, mutex<&Int>(&z));
    lk.with_lock(&*c, |o: &mut &Int| -> Unit { *o = &x; });
    x = 9;
    lk.with_lock(&*c, |o: &mut &Int| -> Int { **o })
}
