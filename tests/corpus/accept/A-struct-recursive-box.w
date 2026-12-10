// corpus.md §5.L.12 A-struct-recursive-box ✅ A recursive field in a `Box` has a finite size


//~ OUTCOME value 0
struct L: forget { v: Int, next: Box[home] L }
struct M: forget { v: Int }
fn main() -> Int { 0 }
//| struct L: forget { v: Int, next: Box[home] L }
//| struct M: forget { v: Int }
//| fn main() -> Int { 0 }
