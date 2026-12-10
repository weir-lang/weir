// corpus.md §5.K.3 R-drop-field-once ❌ R-DropRow; Core W reports R-Bound

// --- shared setup ---
effect Park { once op park() -> Unit; }
handler Stop for Park { once park() cont k { cancel k } }
struct Inner: destruct {} drop[p: Park] { p.park() }
// --- case ---
// a field's drop glue suspends at a cancellable kind, so A ∈ ω_drop (monitor: cleanup-escape). Core W reports R-Bound (decision 125): the glue is checked once, inference narrows the bound that would remove the error, and R-Bound is at the `destroy` (or `retire`) that supplies the capability. droprow(Outer) includes the field glue of Inner, which suspends at a cancellable kind: A ∈ ω_drop.
//~ ERROR R-Bound @12
//~ UNCHECKED violation cleanup-escape
struct Outer: destruct { i: Inner }
fn main() -> Unit { with p = Stop { let o = Outer { i: Inner {} }; destroy o } }
//| struct Inner: destruct {} drop[p: Park] { p.park() }
//| struct Outer: destruct { i: Inner }
//| with p = Stop { let o = Outer { i: Inner {} }; destroy o }
