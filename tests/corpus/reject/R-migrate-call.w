// corpus.md §5.K.4 R-migrate-call ❌ R-Migrate The S edge of a call through a `strict` executor carries the policy (R-Call, R-Migrate)


//~ ERROR R-Migrate @7
//~ UNCHECKED violation migration
fn wait[io: Io]() -> Unit { io.readable() }
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { let c = rc[alloc](1); wait[io]() on_abort { destroy c }; let x = *c; destroy c; x } }
//| fn wait[io: Io]() -> Unit { io.readable() }
//| fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { let c = rc[alloc](1); wait[io]() on_abort { destroy c }; let x = *c; destroy c; x } }
