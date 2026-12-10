// corpus.md §5.S.2 R-loan-received-handle-copy-array-replace ❌ W-Type: a closure `f` calls copies the `&mut` an `&Rc[heap] S2` parameter's payload holds, to an `Array[1] Int`, and writes an element through the copy with `array_replace(&mut *q, 0usize, 5)`; the function reads the element through the parameter after the call (hole 7330)
// W-Type rejects the copy `q = (*x).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the spawn: the operand `&mut *q`'s write landed on the captured stand-in (`note_landed`), so the child's start ended the entry loan of `*x`. Unchecked, frozen-referent reports the read. spikes/r7100-loan/handle-copy/ row rc-child-copy-arep-after. Vehicle (round r13000): the `Nursery` child that ran this closure is now a plain call of it; the stack was incidental to the property, which is the closure's write, and the run's verdict is unchanged.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Array[1] Int }
fn f(x: &Rc[heap] S2) -> Int {
    {
        let k = || -> Unit { let q = (*x).r; let o = array_replace(&mut *q, 0usize, 5); };
        k()
    };
    array_get(&*(*x).r, 0usize)
}
fn main[al: Alloc]() -> Int {
    let n = [0];
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
