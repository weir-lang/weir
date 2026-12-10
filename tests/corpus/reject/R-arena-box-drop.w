// corpus.md §5.K.3 R-arena-box-drop ❌ R-RegionRef

// --- shared setup ---
struct Guard: destruct {} drop { event("drop:guard") }
// --- case ---
// needs_drop goes through `Box`, so `Box[_] Guard` cannot be stored in an arena (monitor: region-liveness).
//~ ERROR R-RegionRef @9
//~ UNCHECKED violation region-liveness
fn main[alloc: Alloc]() -> Unit { let a = arena[alloc](); let b = new[alloc] Guard {}; let r = alloc_ref(a, b); () }
//| let a = arena(); let b = new[alloc] Guard {}; let r = alloc_ref(a, b)
