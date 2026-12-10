// corpus.md §5.K.4 A-closure-in-activation ✅ R-Owner A closure inside `with s { … }` may use `s.alloc` (R-Owner)

// --- shared setup ---
struct V: forget { x: Int }
fn work[a: Alloc](n: Int) -> Int { let v = new[a] V { x: n }; let r = v.x; forget v; r }
// --- case ---

//~ OUTCOME value 5
fn main[al: Alloc]() -> Int { let s = arena[al](); with s { let f = || -> Int { work[s.alloc](5) }; f() } }
//| fn main() -> Int { let s = arena(); with s { let f = || -> Int { work[s.alloc](5) }; f() } }
