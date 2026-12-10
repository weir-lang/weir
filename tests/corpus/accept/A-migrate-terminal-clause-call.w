// corpus.md §5.K.15 A-migrate-terminal-clause-call ✅ `boom`'s `terminal` clause migrates while holding its borrow argument (`holds_args`) but runs over no body frame (no `inline` op), so `g[t]()`, which never performs `boom`, is no migration point and `r = rc(1)` may stay live across it

// (kills `src/check/eff.rs:66:40: delete ! in CapSig::migrates_inline`)
//~ OUTCOME value 2
effect T2 { raise op boom(x: &Int) -> !; }
handler C[pr: Process] for T2 { terminal boom(x: &Int) { with io = WorkStealing { io.readable() }; let y = *x; pr.abort() } }
struct U: destruct { x: Int }
fn g[t: T2]() -> Int { let u = U { x: 1 }; destroy[t] u; 1 }
fn main[pr: Process, alloc: Alloc, fr: Free]() -> Int { with t = C[pr] { let r = rc[alloc](1); let x = g[t](); let s = *r +% x; destroy r; s } }
//| handler C[pr: Process] for T2 { terminal boom(x: &Int) { with io = WorkStealing { io.readable() }; let y = *x; pr.abort() } }
