// corpus.md §5.K R-escape-lock-runs-a-closure-by-its-name ❌ R-Escape: the lock runs `f`, a closure bound before, which stores a borrow of the payload outside the lock
//~ ERROR R-Escape @7
//~ UNCHECKED violation frozen-referent
struct Q: forget { f: &Int }
fn main[lk: Lock]() -> Int {
    let z = 7; let t = mutex<Int>(4); let p = Q { f: &z };
    let f = |y: &mut Int| -> Unit { p.f = &*y; };
    lk.with_lock(&t, f);
    lk.with_lock(&t, |y: &mut Int| -> Unit { *y = 5; });
    *p.f
}
