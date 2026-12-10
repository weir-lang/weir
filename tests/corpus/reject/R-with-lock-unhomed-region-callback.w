// corpus.md §5.K.48 R-with-lock-unhomed-region-callback ❌ W-Type: `with_lock` on a mutex whose payload is not homed takes a callback binding no region
// (kills `src/check/calls.rs:3503:26: replace && with || in Checker<'p>::check_with_lock`) only a homed payload's callback binds the mutex's region; an unhomed one takes `fn(&mut T) -> U`. Static only.
//~ ERROR W-Type @6
fn main[l: Lock]() -> Int {
    let m = mutex(5);
    let n = l.with_lock(&m, for<r: region> |c: &mut Int| -> Int { *c });
    destroy m;
    n
}
