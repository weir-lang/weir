// corpus.md §5.S.2 R-loan-received-handle-child-write-only ❌ W-Type, R-Spawn: R-loan-received-handle-child-write with the read before the closure's call, where R-Loan's report was the child holding the loan its own start ended (precision boundary of decision 7250)
// W-Type rejects the child's write, an `&mut` reached through the handle being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the spawn: the child captured `h`, which held `f`'s loan of the stand-in, its start ended that loan, and code handed on is judged after its run (decisions 6580, 7050), so the spawn handed on a closure holding an ended loan. Base accepted it; the same spawn with `h` a local `&b` was refused at base and on the merged tree. Unchecked, every path ends in an outcome. Vehicle (round r13000): the `Nursery` child that ran this closure is now a plain call of it; the stack was incidental to the property, which is the closure's write, and the run's verdict is unchanged.
//~ ERROR W-Type @9
//~ ERROR R-Spawn @15
//~ UNCHECKED outcome
struct S2: forget { r: &mut Int }
fn f(h: &Rc[heap] S2) -> Int {
    let x = *(*h).r;
    let k = || -> Unit { *(*h).r = 5; }; k();
    x
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = f(&b);
    destroy b;
    x
}
