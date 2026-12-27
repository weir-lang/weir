// corpus.md §5.K.207 R-loan-lock-payload-pointer-borrow ❌ R-Loan: `z` borrows the pointer a lock lends its callback, and a write through that pointer ends it
// What is ended is the borrow of the pointer `g`, which reads its payload. (decision 16712).
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
fn main[l: Lock]() -> Int {
    let r = mutex(5);
    l.with_lock(&r, |g: &mut Int| -> Int { let z = &g; *g = 4; **z })
}
