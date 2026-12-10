// corpus.md §5.L.8 R-handler-state-tracked ❌ W-ExplicitDrop

// A tracked owner field must be released by `finally`: its release runs registered destructors.
//~ ERROR W-ExplicitDrop @7
//~ UNCHECKED violation explicit-drop
effect Rd { tail op read() -> Int; }
handler H(t: Tracked) for Rd { tail read() { 1 } }
fn main[al: Alloc]() -> Int {
    with h = H(tracked_arena[al]()) { h.read() }
}
//| fn main() -> Int {
//|     with h = H(tracked_arena()) { h.read() }
//| }
