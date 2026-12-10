// corpus.md §5.E R-rt-callback-lock ❌ R-BoundSupply: a closure passed to a `realtime` function takes a blocking lock
// The root `Lock` the closure captures has clause row `{block}`, outside `realtime`'s ground
// (R-BoundSupply clause 2, at the closure); `realtime`'s names admit `with_lock` itself.
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
// --- shared setup ---
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
fn main[Lock: Lock]() -> Int {
    let m = mutex<Int>(0);
    let a: Int = 1;
    render(&mut a, |x: Int| -> Int {
        Lock.with_lock(&m, |t: &mut Int| -> Int {
            *t = *t +% x;
            *t
        })
    });
    a
}
