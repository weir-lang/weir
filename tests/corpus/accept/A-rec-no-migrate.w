// corpus.md §5.L.3 A-rec-no-migrate ✅ R-Migrate

// A recursive call migrates only if the recursion reaches a `strict` handler; nothing here suspends (`value 3`).
//~ OUTCOME value 3
fn rec[alloc: Alloc, fr: Free](n: Int) -> Int { let c = rc[alloc](1); let v = if n == 0 { *c } else { let x = rec[alloc, fr](n -% 1); x +% *c }; destroy c; v }
fn main[alloc: Alloc, fr: Free]() -> Int { rec[alloc, fr](2) }
//| fn rec[alloc: Alloc, fr: Free](n: Int) -> Int { let c = rc[alloc](1); let v = if n == 0 { *c } else { let x = rec[alloc, fr](n - 1); x + *c }; destroy c; v }
