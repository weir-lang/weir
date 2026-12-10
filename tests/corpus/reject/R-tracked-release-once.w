// corpus.md §5.K.3 R-tracked-release-once ❌ R-DropRow; Core W reports R-Bound

// --- shared setup ---
effect Park { once op park() -> Unit; }
handler Stop for Park { once park() cont k { cancel k } }
struct Inner: destruct {} drop[p: Park] { p.park() }
// --- case ---
// the same (as R-drop-field-once), through a tracked release (monitor: cleanup-escape). Core W reports R-Bound (decision 125): the glue is checked once, inference narrows the bound that would remove the error, and R-Bound is at the `destroy` (or `retire`) that supplies the capability. The release row of `t` holds drop glue that suspends at a cancellable kind: A ∈ ω_drop.
//~ ERROR R-Bound @11
//~ UNCHECKED violation cleanup-escape
fn main[al: Alloc]() -> Unit { with p = Stop { let t = tracked_arena[al](); let o = alloc_ref(t, Inner {}); destroy t } }
//| with p = Stop { let t = tracked_arena(); let o = alloc_ref(t, Inner {}); destroy t }
