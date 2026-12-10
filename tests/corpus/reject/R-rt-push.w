// corpus.md §5.E R-rt-push ❌ R-BoundSupply

// --- shared setup ---
struct Voice: forget { id: Int }
// --- case ---
// `realtime`'s names admit `alloc`; the root `Alloc` `main` supplies has clause row `{heap, block, halt}`,
// outside `realtime`'s ground (R-BoundSupply). A non-blocking allocator is admitted (A-bound-fixedbuffer-realtime).
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
fn cb[a: Alloc]() -> Unit within realtime { let v = new[a] Voice { id: 1 }; forget v }
fn main[al: Alloc]() -> Unit { cb[al]() }
//| engine.synth.voices.push(Voice::new());
