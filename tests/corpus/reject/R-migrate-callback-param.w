// corpus.md §5.K.12 R-migrate-callback-param ❌ R-Bound, R-Migrate (the R-Migrate need of the body is the bound `io: Io any` since decision 120)

// `fn h[io: Io](g: fn() -> Int) -> Int { io.readable(); g() }` under `WorkStealing`: `g` is live across the suspension, and its captures are unknown (migration monitor). Callback `g` is live across a `strict` suspension, and what it captures is unknown in `h`.
//~ ERROR R-Bound @8
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
fn h[io: Io](g: fn() -> Int) -> Int { io.readable(); g() }
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { let c = rc[alloc](1); let x = h[io](|| -> Int { *c }) on_abort { destroy c }; destroy c; x } }
