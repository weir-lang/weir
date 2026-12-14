// corpus.md §5.S.2 R-loan-received-handle-child-local-ref ❌ W-Type, R-Spawn: R-loan-received-handle-child-write with the closure and a `&Ref[r] S2` parameter (hole 7250)
// An `alloc_ref` cell is a handle too: W-Type rejects the child's write through the cell's `&mut`, read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the spawn: the shared position above the cell, a loan `f` held, ended where the child may start. Unchecked, frozen-referent reports the read. spikes/r7100-entry/child/ row fn--spawn_local--1--unit--Ref. Vehicle (round r13000): the `Nursery` child that ran this closure is now a plain call of it; the stack was incidental to the property, which is the closure's write, and the run's verdict is unchanged.
//~ ERROR W-Type @8
//~ ERROR R-Spawn @15
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f<r: region>(h: &Ref[r] S2) -> Int {
    let k = || -> Unit { *(*h).r = 5; }; k();
    *(*h).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let ar = arena[al]();
    let b = alloc_ref(ar, S2 { r: &mut n });
    f(&b)
}
