// corpus.md §5.L.5 R-slots-unannotated ❌ W-Type

// `let s = slots[a]()` gives the table no element type or kind. As R-queue-unannotated: `slots()` takes its element type and kind from where it is used; a `let` without a type gives it none. (kills deleting the `NewSlots` arm of the unannotated-`let` check in `check_block_inner`)
//~ ERROR W-Type @5
fn mk[a: Alloc]() -> Slots[Unit, once] { let s = slots[a](); s }
fn main() -> Int { 0 }
