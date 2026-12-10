// corpus.md §5.K.14 A-migrate-closure-portable ✅ A closure capturing only portable values may be live across a `strict` suspension (R-Migrate)

// (kills `src/check/edges.rs:514:9: replace Checker<'p>::closure_portable -> bool with false`)
//~ OUTCOME value 2
fn main() -> Int { with io = WorkStealing { let c = 1; let f = || -> Int { c +% 1 }; io.readable(); f() } }
//| fn main() -> Int { with io = WorkStealing { let c = 1; let f = || -> Int { c + 1 }; io.readable(); f() } }
