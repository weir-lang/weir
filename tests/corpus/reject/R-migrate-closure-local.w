// corpus.md §5.K.12 R-migrate-closure-local ❌ R-Migrate

// `let f = || -> Int { *c }; io.readable(); f()` under `WorkStealing`: a live closure is as portable as its captures (migration monitor). Closure `f` is live across a `strict` suspension and captures non-portable `c`.
//~ ERROR R-Migrate @6
//~ UNCHECKED violation migration
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { let c = rc[alloc](1); let f = || -> Int { *c }; io.readable() on_abort { destroy c }; let v = f(); destroy c; v } }
