// corpus.md §5.U R-return-clause-holds-cont ❌ R-Linear
//~ ERROR R-Linear @7
//~ UNCHECKED violation resume

// A `once` clause `return`s before consuming its continuation binder `k`: `k` is a linear local of the clause scope, so `exit_scope` reports R-Linear and the unchecked run trips the resume monitor.
effect Park { once op park() -> Int; }
handler H for Park { once park() cont k { return 0 } }
fn main() -> Int {
    with p = H { p.park() }
}
