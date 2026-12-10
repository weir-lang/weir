// corpus.md §5.W.25 A-array-elements ✅ R-Array: an array literal and each element built-in in both forms: `array_get`, `array_replace`, `array_ref` and `array_mut` with `[p]` check the index, and without it are proved by `i < a.len`, `a.len` the constant 4 (decision 4350)
// `xs` is `[1, 2, 3, 4]`. The proved reads use a constant index or one guarded by `i < 4usize`; the `[p]` forms take any index. `array_replace` returns the old element (2) and stores 20; `array_mut` adds 100 to element 3 through its borrow; `array_ref` reads element 0. Sum: `2 + 20 + 104 + 1 + 3 + 1 + 104` → value 235.
//~ OUTCOME value 235
fn at(a: &Array[4] Int, i: usize) -> Int {
    if i < 4usize { array_get(a, i) } else { 0 }
}
fn main[p: Panic]() -> Int {
    let xs = [1, 2, 3, 4];
    let old = array_replace(&mut xs, 1usize, 20);
    let got = array_get[p](&xs, 1usize);
    let m = array_mut[p](&mut xs, 3usize);
    *m = *m +% 100;
    let last = at(&xs, 3usize);
    let r = array_ref(&xs, 0usize);
    let first = *r;
    let old3 = array_replace[p](&mut xs, 2usize, 30);
    let e = array_mut(&mut xs, 0usize);
    *e = 1;
    let q = array_ref[p](&xs, 3usize);
    old +% got +% last +% first +% old3 +% array_get(&xs, 0usize) +% *q
}
