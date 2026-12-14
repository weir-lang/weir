// corpus.md §5.S.2 R-loan-received-handle-child-nested ❌ W-Type, R-Spawn: a closure handed on receives `& &Rc[heap] S2` and calls a closure whose own closure writes through it, then reads it after the call (hole 7250)
// A capture of a capture: W-Type rejects the inner closure's write, an `&mut` reached through the handle being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the call of `k` and the spawn, the child's start ending the loan the outer closure held of the stand-in (`ClosureSig::writes` naming the child's copy). Unchecked, frozen-referent reports the read. spikes/r7100-entry/child/ row closure--spawn--2--unit--sRc. Vehicle (round r13000): the `Nursery` child that ran this closure is now a plain call of it; the stack was incidental to the property, which is the closure's write, and the run's verdict is unchanged.
//~ ERROR R-Spawn @12
//~ ERROR W-Type @14
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn app(g: fn(& &Rc[heap] S2) -> Int, x: & &Rc[heap] S2) -> Int { g(x) }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = app(|x: & &Rc[heap] S2| -> Int {
        {
            let c = || -> Unit { let k = || -> Unit { *(**x).r = 5; }; k(); };
            c()
        };
        *(**x).r
    }, &rb);
    destroy b;
    v
}
