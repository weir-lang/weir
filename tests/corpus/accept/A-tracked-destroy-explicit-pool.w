// corpus.md §5.O.6 A-tracked-destroy-explicit-pool ✅ R-DropRow

// `destroy[s.free] t` for a tracked owner: the checker takes the explicit capabilities as the pool for the release's glue (R-DropRow clause 9), and so does the interpreter
// (`DropCaps::Pool`), with no `Free` in scope lexically. Before the fix the interpreter ignored them for an owner and resolved lexically (ambient monitor). Value ().
//~ OUTCOME value ()
struct G: destruct { x: Int } drop[f: Free] { () }
fn main[al: Alloc]() -> Unit { let s = arena[al](); let t = tracked_arena[al](); let g = alloc_ref(t, G { x: 1 }); destroy[s.free] t }
//| struct G: destruct { x: Int } drop[f: Free] { () }
//| fn main() -> Unit { let s = arena(); let t = tracked_arena(); let g = alloc_ref(t, G { x: 1 }); destroy[s.free] t }
