// corpus.md §5.S.2 R-loan-received-handle-copy-handed-copy ❌ W-Type: a closure handed to a callee copies the `&mut` an `&Rc[heap] S2` parameter's payload holds and writes through the copy; the function reads through the parameter after (hole 7299)
// W-Type rejects the copy `q = (*x).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported handing the closure on: the copy's write landed on the captured stand-in (`note_landed`), so handing the closure on ended the entry loan of `*x` (`run_ends_loans`). Unchecked, frozen-referent reports the read. spikes/r7100-loan/handle-copy/ row rc-handed-copy-w-after.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f(x: &Rc[heap] S2) -> Int {
    run0(|| -> Unit { let q = (*x).r; *q = 5; });
    *(*x).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
