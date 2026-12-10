// corpus.md §5.K.14 R-migrate-declared-edge ❌ R-Migrate, R-UnusedCap

// A call passing a `strict` executor takes its declared S edge even when the callee never suspends (R-Call, Principle 5). (kills `src/check/calls.rs:233:26: replace |= with &= in Checker<'p>::call_eff`)
//~ ERROR R-Migrate @7
//~ ERROR R-UnusedCap @6
fn idle[io: Io]() -> Unit { () }
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { let c = rc[alloc](1); idle[io](); let v = *c; destroy c; v } }
//| fn idle[io: Io]() -> Unit { () }
//| fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { let c = rc[alloc](1); idle[io](); let v = *c; destroy c; v } }
