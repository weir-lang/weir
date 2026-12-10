// corpus.md §5.O.7 R-migrate-bound-holds-args ❌ R-Bound

// `fn f[d: Die, alloc: Alloc]() -> Int { let c = rc[alloc](P { v: 1 }); d.die(&(*c).v) }` infers `any` for `d`, which the handler supplied does not satisfy. That handler's `terminal` clause `die(r: &Int) { with io = WorkStealing { io.readable() }; let x = *r; pr.abort() }` neither migrates the body nor runs over it. It only holds its borrow argument across a migration (`holds_args`) (migration monitor). `f` infers `any` for `d`: the `terminal` clause of `D` neither migrates the body nor runs over it, but it holds its borrow argument across its own migration (`holds_args` only).
//~ ERROR R-Bound @9
struct P: forget { v: Int }
effect Die { terminal op die(r: &Int) -> !; }
handler D[pr: Process] for Die { terminal die(r: &Int) { with io = WorkStealing { io.readable() }; let x = *r; pr.abort() } }
fn f[d: Die, alloc: Alloc]() -> Int { let c = rc[alloc](P { v: 1 }); d.die(&(*c).v) }
fn main[pr: Process, alloc: Alloc]() -> Int { with d = D[pr] { f[d, alloc]() } }
