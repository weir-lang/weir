// corpus.md §5.R.3 R-slot-op-outside-handler ❌ R-ContCapture

// `slot_new(s)` in a function: a table is only handler state, and a function owns none. Static only. `slot_new` outside a handler's clauses and `finally`: a table is only handler state, and a function owns none (R-ContCapture).
//~ ERROR R-ContCapture @5
fn mk(s: &Slots[Unit, once]) -> Waker { slot_new(s) }
fn main() -> Int { 0 }
