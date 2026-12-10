// corpus.md §5.O.7 R-migrate-callback-held-self ❌ R-Migrate

// `fn twice(g: fn() -> Unit) -> Int { g(); g(); 1 }` with a closure that reads an `Rc` and then suspends on `WorkStealing`. The closure is held across its own first call, and its captures may not move (migration monitor).
//~ ERROR R-Migrate @7
//~ UNCHECKED violation migration
fn twice(g: fn() -> Unit) -> Int { g(); g(); 1 }
fn main[alloc: Alloc, fr: Free]() -> Int { let c = rc[alloc](1); let x = with io = WorkStealing { twice(|| -> Unit { let y = *c; io.readable() }) }; destroy c; x }
