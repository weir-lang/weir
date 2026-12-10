// corpus.md §5.O.7 A-migrate-callback-held-self-portable ✅ `twice(|| -> Unit { io.readable() })` under `WorkStealing`

// The closure held across its own call migrates the task but captures only a portable token, so it may move. Value 1. `twice` holds `g` across its own first call; the closure supplied migrates the task but captures only a portable token, so it may move.
//~ OUTCOME value 1
fn twice(g: fn() -> Unit) -> Int { g(); g(); 1 }
fn main() -> Int { with io = WorkStealing { twice(|| -> Unit { io.readable() }) } }
