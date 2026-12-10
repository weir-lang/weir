// corpus.md §5.M.1 R-fnvalue-assign ❌ W-FnValue

// A fn value's summary is fixed where it is bound: assigning another closure would change it.
//~ ERROR W-FnValue @8
fn main() -> Unit {
    let c = || -> Unit { event("c") };
    let d = || -> Unit { event("d") };
    c = d;
    c()
}
