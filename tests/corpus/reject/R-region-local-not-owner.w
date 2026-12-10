// corpus.md §5.M.1 R-region-local-not-owner ❌ W-Name

// A type names a region through an owner binding; an `Int` local is none.
//~ ERROR W-Name @7
//~ UNCHECKED ill-formed
struct P: forget { x: Int }
fn main() -> Unit { let x = 1; let b: Ref[x] P = leak_ref(x, P { x: 1 }); () }
