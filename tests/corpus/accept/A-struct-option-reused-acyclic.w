// corpus.md §5.L.12 A-struct-option-reused-acyclic ✅ W-Type
// A declaration used at two arguments on one path, `Option<Option<B>>` beside `Option<B>`, is no cycle: `A`, on a cycle only through its `Box`, has a finite size (decision 11675).
//~ OUTCOME value 0
struct Pair<X, Y>: forget { x: X, y: Y }
struct B: forget { v: Int }
struct A: forget { next: Option<Box[home] A>, p: Pair<Option<B>, Option<Option<B>>> }
fn main() -> Int { 0 }
//| struct Pair<X, Y>: forget { x: X, y: Y }
//| struct B: forget { v: Int }
//| struct A: forget { next: Option<Box[home] A>, p: Pair<Option<B>, Option<Option<B>>> }
//| fn main() -> Int { 0 }
