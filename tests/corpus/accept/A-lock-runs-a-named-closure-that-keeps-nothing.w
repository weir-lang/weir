// corpus.md §5.K A-lock-runs-a-named-closure-that-keeps-nothing ✅ the lock runs `f`, a closure bound before, which writes the payload and keeps no borrow of it
//~ OUTCOME value 5
fn main[lk: Lock]() -> Int {
    let n = 1;
    let t = mutex<Int>(4);
    let f = |y: &mut Int| -> Unit { *y = *y +% n; };
    lk.with_lock(&t, f);
    n = 0;
    lk.with_lock(&t, |y: &mut Int| -> Int { *y })
}
