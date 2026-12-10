// corpus.md §5.W.13 A-with-lock-callback-param-plain ✅ W-ClosureBorrow
// A `with_lock` callback parameter whose return type carries no borrow is handed on unchanged: the check fires only when the callback's return carries a borrow (decision 435); kills src/check/calls.rs:2806:53 `&&`→`||`, which would reject any callback parameter whatever its return type.
//~ OUTCOME value 1
fn bump[l: Lock](m: &Mutex[Int], g: fn(&mut Int) -> Int) -> Int {
    l.with_lock(m, g)
}
fn main[l: Lock]() -> Int {
    let m = mutex(0);
    bump[l](&m, |t: &mut Int| -> Int { *t = *t +% 1; *t })
}
