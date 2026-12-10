// corpus.md §5.K.6 R-region-cap-non-owner ❌ W-Name

// `x.alloc` requires `x` to be a region owner.
//~ ERROR W-Name @7
//~ UNCHECKED ill-formed
struct P: forget { x: Int }
fn main() -> Int { let x = 1; let b = new[x.alloc] P { x: 1 }; 0 }
//| let x = 1; let b = new[x.alloc] P { x: 1 }
