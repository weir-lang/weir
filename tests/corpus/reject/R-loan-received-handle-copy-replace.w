// corpus.md §5.S.2 R-loan-received-handle-copy-replace ❌ W-Type: a closure handed to a callee copies the `&mut` an `&Rc[heap] S2` parameter's payload holds and writes through the copy with `replace(&mut *q, 5)`; the function reads through the parameter after (hole 7330, mutant 88003)
// W-Type rejects the copy `q = (*x).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported handing the closure on: the built-in's operand `&mut *q`, a write where it is made, landed on the captured stand-in the entry loan froze (`note_landed`), as `*q = 5` did (R-loan-received-handle-copy-handed-copy), so handing the closure on ended the entry loan of `*x`. Unchecked, frozen-referent reports the read. spikes/r7100-loan/handle-copy/ row rc-handed-copy-rep-after.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f(x: &Rc[heap] S2) -> Int {
    run0(|| -> Unit { let q = (*x).r; let o = replace(&mut *q, 5); });
    *(*x).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
