// corpus.md §5.K.208 R-explicit-drop-of-a-struct-with-a-boxed-closure ❌ W-ExplicitDrop: `e` holds a boxed closure and is never destroyed
// Found by breaking the self-hosted interpreter: with a mutant of `swept` (region.weir) it ended otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @7
//~ UNCHECKED violation explicit-drop
struct Emitter: destruct { on_event: Box[heap] dyn fn(Int) -> Unit }
fn main[al: Alloc]() -> Int {
    let e = Emitter { on_event: dyn[al] |x: Int| -> Unit {} };
    0
}
