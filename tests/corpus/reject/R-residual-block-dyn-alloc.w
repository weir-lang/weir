// corpus.md §5.K R-residual-block-dyn-alloc ❌ R-Residual: boxing a closure asks its `Alloc` for storage, which a `within` block that excludes `Alloc` does not admit
// `dyn[al]` performs `alloc` on `al` as `new[al]` does (R-Dyn clause 1), so it is in the residual of the block it is written in (R-Residual clause 6).
//~ ERROR R-Residual @8
//~ UNCHECKED violation effect-row
// --- shared setup ---
limit soft = names except {Alloc, Free};
// --- program ---
fn f[al: Alloc]() -> Unit { within soft { let b = dyn[al] |x: Int| -> Int { x }; destroy b; } }
fn main[al: Alloc]() -> Int { f[al](); 0 }
