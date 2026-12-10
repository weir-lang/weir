// corpus.md §5.K.14 A-destroy-empty-caps ✅ `destroy[]` with an empty capability list is allowed on a value without a destructor

// (kills `src/check/drops.rs:173:25: replace match guard !got.is_empty() with true in Checker<'p>::check_destroy`)
//~ OUTCOME value 4
struct P: forget { x: Int }
fn main[alloc: Alloc, fr: Free]() -> Int { let b = new[alloc] P { x: 4 }; let n = b.x; destroy[] b; n }
//| struct P: forget { x: Int }
//| fn main[alloc: Alloc, fr: Free]() -> Int { let b = new[alloc] P { x: 4 }; let n = b.x; destroy[] b; n }
