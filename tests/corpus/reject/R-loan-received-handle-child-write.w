// corpus.md §5.S.2 R-loan-received-handle-child-write ❌ W-Type, R-Spawn: a closure `f` calls writes through the `&mut` a function's `&Rc[heap] S2` parameter reaches, and the function reads it after the call (hole 7250, found by mutation: mutant 61180)
// W-Type rejects the child's write, an `&mut` reached through the `Rc` being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the spawn: `f` held a loan of `h`'s stand-in from its caller, which the child's start (a call of its body, R-Spawn clause 11) ended, so the spawn handed on a closure holding the loan its run ended, the read after the `with` adding no report (decision 7207). Unchecked, frozen-referent reports the read. Witness: spikes/r7100-entry/mutate-findings/m61180-min.w. Vehicle (round r13000): the `Nursery` child that ran this closure is now a plain call of it; the stack was incidental to the property, which is the closure's write, and the run's verdict is unchanged.
//~ ERROR W-Type @8
//~ ERROR R-Spawn @14
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(h: &Rc[heap] S2) -> Int {
    let k = || -> Unit { *(*h).r = 5; }; k();
    *(*h).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = f(&b);
    destroy b;
    x
}
