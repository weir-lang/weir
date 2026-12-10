// corpus.md §5.R.6 R-slot-cancel-all-in-function ❌ R-ContCapture: R-Par clause 11 lets a clause request `slot_cancel_all` (a request readies nothing), not a function: the table is handler state, which only its clauses and `finally` name. Static only

//~ ERROR R-ContCapture @4
fn halt_all[rx: Reactor](t: &Slots[Unit, once]) -> Unit { slot_cancel_all[rx](t) }
fn main() -> Int { 0 }
