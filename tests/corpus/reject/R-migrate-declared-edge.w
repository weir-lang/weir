// corpus.md §5.K.14 R-migrate-declared-edge ❌ R-Migrate

// A call passing a `strict` executor to a function that suspends on it moves the caller's frames, whatever its clause does (R-Call, Principle 5). The twin A-pause-strict-handler-read-across-an-rc suspends on nothing.
//~ ERROR R-Migrate @6
fn idle[io: Io]() -> Unit { shield { io.readable() } }
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { let c = rc[alloc](1); idle[io](); let v = *c; destroy c; v } }
//| fn idle[io: Io]() -> Unit { shield { io.readable() } }
//| fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { let c = rc[alloc](1); idle[io](); let v = *c; destroy c; v } }
