// corpus.md §5.O.7 R-migrate-callback-held ❌ R-Migrate

// `fn run(g: fn() -> Unit) -> Int { let r = rc[alloc](1); g(); *r }` called with a closure that suspends on `WorkStealing`. The callee holds an `Rc` across its call of `g`, which moves the task with `run`'s frame (migration monitor). (§8.12).
//~ ERROR R-Migrate @7
//~ UNCHECKED violation migration
fn run[alloc: Alloc, fr: Free](g: fn() -> Unit) -> Int { let r = rc[alloc](1); g() on_abort { destroy r }; let x = *r; destroy r; x }
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { run[alloc, fr](|| -> Unit { io.readable() }) } }
