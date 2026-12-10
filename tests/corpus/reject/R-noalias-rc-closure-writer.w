// corpus.md §5.S.6 R-noalias-rc-closure-writer ❌ R-Spawn: a shared borrow into an `Rc` payload handed beside a closure writing the payload through another handle, to a callee that marks the borrow `noalias readonly` (decision 7970)
// `g` takes `a` for storage nothing it is handed writes (R-Spawn clause 15: a writer of region storage is never handed beside what reaches it). Unchecked, `g` reads `(*x).v` through `a`, `f()` writes it through `y`, and `g` reads it again: `noalias` on a `noalias readonly` parameter. frozen-referent does not see it: the payload is past a handle, which no borrow freezes (core.md §8.23 [GAP]s).
//~ ERROR R-Spawn @14
//~ UNCHECKED violation noalias
struct P: forget { v: Int }
fn g(a: &Int, f: fn() -> Unit) -> Int {
    let k = *a;
    f();
    k +% *a
}
fn main[al: Alloc, fr: Free]() -> Int {
    let x = rc[al](P { v: 1 });
    let y = rc_clone(&x);
    let v = g(&(*x).v, || -> Unit { (*y).v = 2 });
    destroy y;
    destroy x;
    v
}
