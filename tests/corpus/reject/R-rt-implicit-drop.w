// corpus.md §5.E R-rt-implicit-drop ❌ R-BoundSupply

// --- shared setup ---
struct Patch: forget { id: Int }
// --- case ---
// Core W writes the implicit drop of the replaced patch; it frees on the audio thread.
// `realtime`'s names admit `free`; the root `Free` `main` supplies has clause row `{heap, block, halt}`,
// outside `realtime`'s ground (R-BoundSupply). An arena's `Free`, whose row is `{}`, would be admitted.
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
fn cb[fr: Free](old: Box[_] Patch) -> Unit within realtime { destroy old }
fn main[al: Alloc, fr: Free]() -> Unit {
    let p = new[al] Patch { id: 1 };
    cb[fr](p)
}
//| engine.synth.patch = patch;
