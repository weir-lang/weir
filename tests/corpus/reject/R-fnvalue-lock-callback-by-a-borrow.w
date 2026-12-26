// corpus.md §5.K.207 R-fnvalue-lock-callback-by-a-borrow ❌ W-FnValue: `with_lock` is handed `*z`, where `z` borrows a callback parameter
// A lock's callback is a `fn` value handed on like another's.
//~ ERROR W-FnValue @7
fn app[lk: Lock](f: fn(&mut Int) -> Unit) -> Int {
    let z = &mut f;
    let m = mutex(1);
    lk.with_lock(&m, *z);
    1
}
fn main[lk: Lock]() -> Int { app[lk](|x: &mut Int| -> Unit { *x = 2; }) }
