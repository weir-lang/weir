// corpus.md §5.K.18 A-slots-if-join ✅ W-Type

// An `if` joins `slots[a]()` with a `Slots[Unit, once]`: the fresh table is below every `Slots` type. Outcome value 0. (executor mutation pass; kills `join_ty`'s `NewSlots` arm deleted)
//~ OUTCOME value 0
fn fresh[a: Alloc]() -> Slots[Unit, once] { slots[a]() }
fn either[a: Alloc]() -> Slots[Unit, once] { if coin() { slots[a]() } else { fresh[a]() } }
fn main() -> Int { 0 }
