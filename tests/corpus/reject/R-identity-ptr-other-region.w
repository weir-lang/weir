// corpus.md §5.D.1 R-identity-ptr-other-region ❌ W-Type: `rd(p: Ptr[heap] P)` handed a pointer to a raw allocation made through an arena's `Alloc`
// Decision 12877 (a mutant of the review's diff survived without it; the review's probe L18). Unchecked, `region-identity` fires at `rd`'s entry: a pointer's region is its allocation's (`RawAlloc::region`), the arena's, where its type names `heap`.
//~ ERROR W-Type @7
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
fn rd(p: Ptr[heap] P) -> Int { 3 }
fn main[al: Alloc]() -> Int { let a = arena[al](); let n = with a { let p = alloc_raw<P>[a.alloc](1usize); rd(p) }; destroy a; n }
