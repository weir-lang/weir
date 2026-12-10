// corpus.md §5.S.6 R-noalias-unsafe-ptr-mut ❌ W-Type: an unrelated `let`; unchecked, two `ptr_mut` borrows of one raw slot handed to parameters marked `noalias` (accepted inside `unsafe`, whose `&mut`s must be unique: no checker hole, decision 7977)
// Without the `let`, the checker accepts it: `a` and `b` come from two `ptr_mut` calls, raw provenance R-Loan does not follow. Once handed to a marked parameter an `&mut` made from a raw pointer is one like any other: `g`'s `a` and `wr`'s `x` each get a tag, `g` writes the slot through `a`, `f()` through `x`, and `g` reads it through `a`: `noalias`. That `&mut` is unique is the obligation of the `unsafe` code that made it, as `raw`'s are (design decision 65, core.md §8.20, §8.24): the violation is a bug in that code, and the monitor names it that code's, since both routes went through the user's own `ptr_mut` (decision 10820). What stays unseen is an access through the pointer itself (§8.24 [GAP]).
//~ ERROR W-Type @8
//~ UNCHECKED violation noalias
fn wr(x: &mut Int) -> Unit { *x = 2 }
fn g(a: &mut Int, f: fn() -> Unit) -> Int { *a = 1; f(); *a }
fn main[al: Alloc]() -> Int {
    let bad: Bool = 1;
    let q = alloc_raw<Int>[al](1usize);
    unsafe { ptr_write(q, 0) };
    let a = unsafe { ptr_mut(q) };
    let b = unsafe { ptr_mut(q) };
    let r = g(a, || -> Unit { wr(b) });
    unsafe { free_raw[al](q, 1usize) };
    r
}
