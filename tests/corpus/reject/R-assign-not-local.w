// corpus.md §5.M.1 R-assign-not-local ❌ W-Name, W-Type

// Assignment targets a local place: not a capability, not an rvalue, not through `&`.
//~ ERROR W-Name @9
//~ ERROR W-Type @10
//~ ERROR W-Type @13
//~ UNCHECKED ill-formed
fn main() -> Unit {
    t = 1;
    1 = 2;
    let x = 1;
    let r = &x;
    *r = 2;
    ()
}
