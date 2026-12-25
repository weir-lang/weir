// corpus.md §5.R.6 A-closure-callback-borrowed-local ✅ A closure calls its function's callback with an `&mut` of a local, and with an `&`: a `fn` value is never re-pointed (W-ClosureBorrow clause 6), so the callback reaches neither (decision 16352)

//~ OUTCOME value 43
fn run(f: fn() -> Unit) -> Unit { f() }
fn with_local(put: fn(&mut Int) -> Unit, read: fn(&Int) -> Unit) -> Int {
    let k = 40;
    run(|| -> Unit { put(&mut k); read(&k); put(&mut k) });
    k
}
fn main() -> Int {
    let seen = 0;
    let n = with_local(|x: &mut Int| -> Unit { *x = *x +% 1 }, |x: &Int| -> Unit { seen = *x });
    if seen == 41 { n +% 1 } else { 0 }
}
