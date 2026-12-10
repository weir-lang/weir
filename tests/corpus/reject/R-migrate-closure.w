// corpus.md §5.K.4 R-migrate-closure ❌ R-Migrate A closure's S edge through a `strict` executor keeps the policy at its call (R-Migrate)


//~ ERROR R-Migrate @6
//~ UNCHECKED violation migration
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { let c = rc[alloc](1); let w = || -> Unit { io.readable() }; w() on_abort { destroy c }; let v = *c; destroy c; v } }
//| fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { let c = rc[alloc](1); let w = || -> Unit { io.readable() }; w() on_abort { destroy c }; let v = *c; destroy c; v } }
