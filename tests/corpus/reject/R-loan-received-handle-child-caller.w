// corpus.md §5.S.2 R-loan-received-handle-child-caller ❌ W-Type, R-Spawn: a function receiving `&mut &Rc[heap] S2` calls a closure writing through it and reads nothing after; its caller reads through its own `rb` after the call (hole 7250)
// W-Type rejects the child's write, an `&mut` reached through the handle being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the spawn: `f` held the shared position below the `&mut` as a loan from its caller, which the child's start ended, so the spawn handed on a closure holding the ended loan (one report with `f`'s exit, decision 7207). Base accepted it, and the caller's read through `rb` sees the child's write. Unchecked, frozen-referent reports the caller's read. spikes/r7100-entry/child/ row fn--spawn--1--caller--mRc. Vehicle (round r13000): the `Nursery` child that ran this closure is now a plain call of it; the stack was incidental to the property, which is the closure's write, and the run's verdict is unchanged.
//~ ERROR W-Type @8
//~ ERROR R-Spawn @15
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(x: &mut &Rc[heap] S2) -> Int {
    let k = || -> Unit { *(**x).r = 5; }; k();
    0
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = f(&mut rb);
    let u = *(*rb).r;
    destroy b;
    u
}
