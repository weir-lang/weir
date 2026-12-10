// corpus.md §5.S.6 R-noalias-safe-beside-unsafe ❌ R-Loan: two `&mut`s of one local handed to parameters marked `noalias`, in a program whose `unsafe` blocks touch only a raw slot (decision 10820)
// `R-noalias-unsafe-ptr-mut` with its `ptr_mut` borrows replaced by safe ones: `x` is read out of the raw slot and `a` and `b` borrow it, so R-Loan rejects the call, where `b` ended `a`'s loan and the closure reaches `x` beside `a`. Unchecked, `f()` writes `x` through `wr`'s parameter and `g` reads it through `a`: `noalias`. Neither route went through a raw-pointer built-in, so the hit is the checker's obligation, though the program has `unsafe` blocks (core.md §8.24 *Reporting*).
//~ ERROR R-Loan @13
//~ UNCHECKED violation noalias
fn wr(x: &mut Int) -> Unit { *x = 2 }
fn g(a: &mut Int, f: fn() -> Unit) -> Int { f(); *a }
fn main[al: Alloc]() -> Int {
    let q = alloc_raw<Int>[al](1usize);
    unsafe { ptr_write(q, 0) };
    let x = unsafe { ptr_read(q) };
    let a = &mut x;
    let b = &mut x;
    let r = g(a, || -> Unit { wr(b) });
    unsafe { free_raw[al](q, 1usize) };
    r
}
