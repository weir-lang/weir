// corpus.md §5.D.1 R-loan-lock-callback-replaces-its-mutex ❌ R-Loan: the callback of a lock writes the mutex whose payload it is lent
//~ ERROR R-Loan @5
fn main[lk: Lock]() -> Int {
    let x = mutex(6);
    lk.with_lock(&x, |p: &mut Int| -> Int { x = mutex(3); *p })
}
