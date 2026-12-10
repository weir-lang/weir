// corpus.md §5.S.2 R-loan-received-handle-copy-child-holder ❌ W-Type: a closure `f` calls hands a struct holding the `&mut` an `&Rc[heap] S2` parameter's payload holds, by value, to a callee that writes through it; the function reads through the parameter after the call (hole 7299)
// W-Type rejects the copy `(*x).r` into the struct, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the spawn: the struct handed on by value was a writer (`writer_ends_loans`) whose write landed on the captured stand-in, so the child's start ended the entry loan of `*x`. Unchecked, frozen-referent reports the read. spikes/r7100-loan/handle-copy/ row rc-child-hdw-w-after. Vehicle (round r13000): the `Nursery` child that ran this closure is now a plain call of it; the stack was incidental to the property, which is the closure's write, and the run's verdict is unchanged.
//~ ERROR W-Type @9
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct Hd: forget { m: &mut Int }
fn wh(h: Hd) -> Unit { *h.m = 5 }
fn f(x: &Rc[heap] S2) -> Int {
    let k = || -> Unit { wh(Hd { m: (*x).r }); }; k();
    *(*x).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
