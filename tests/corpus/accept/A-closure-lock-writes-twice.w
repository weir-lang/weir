// corpus.md §5.K.34 A-closure-lock-writes-twice ✅ value 1: a closure handed on writes twice through the `&mut` a captured mutex holds, which the code around it may have replaced: the write goes through the mutex's own loan as well (W-ClosureBorrow clause 8; decision 16401)
//~ OUTCOME value 1
fn ap(f: fn() -> Int) -> Int { f() }
fn main[lk: Lock]() -> Int {
    let a = 1; let b = 2;
    let c = mutex<&mut Int>(&mut a);
    let f = || -> Int {
        lk.with_lock(&c, |y: &mut &mut Int| -> Unit { **y = 5 }); lk.with_lock(&c, |y: &mut &mut Int| -> Unit { **y = 6 }); 1 };
    lk.with_lock(&c, |y: &mut &mut Int| -> Unit { *y = &mut b });
    ap(f)
}
