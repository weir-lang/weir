// corpus.md §5.L.12 A-struct-option-cycle-boxed ✅ W-Type
// The two-struct cycle through `Option` with a `Box` in it has a finite size (decision 11675).
//~ OUTCOME value 0
struct B: forget { n: Option<C> }
struct C: forget { n: Option<Box[home] B> }
fn main() -> Int { 0 }
//| struct B: forget { n: Option<C> }
//| struct C: forget { n: Option<Box[home] B> }
//| fn main() -> Int { 0 }
