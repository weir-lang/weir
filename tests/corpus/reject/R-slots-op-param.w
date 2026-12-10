// corpus.md §5.R.3 R-slots-op-param ❌ R-Linear, R-ContCapture

// An op parameter of type `Slots[Unit, once]` would carry continuations across the handler boundary; the clause cannot consume it either. Static only.
//~ ERROR R-ContCapture @7
//~ ERROR R-Linear @7
effect E { tail op give(s: Slots[Unit, once]) -> Unit; }
handler H for E { tail give(s: Slots[Unit, once]) { slot_drop(s) } }
fn main() -> Int { 0 }
