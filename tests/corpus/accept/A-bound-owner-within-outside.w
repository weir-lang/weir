// corpus.md §5.E A-bound-owner-within-outside ✅ R-BoundSupply: R-rt-within-handed-owner with the allocation through the handed arena outside the `within realtime` block (decision 6443)
// Rewritten over an owner from the budget case A-budget-inline-within-outside. The block runs nothing of the arena, so it is handed nothing; the allocation runs the backing `main` chose outside any limited extent.
//~ OUTCOME value 440
struct Voice: destruct { pitch: Int }
fn f(s: Arena) -> Int {
    let t = with s { let v = new[s.alloc] Voice { pitch: 440 }; let t = v.pitch; destroy v; t };
    within realtime { t }
}
fn main[al: Alloc]() -> Int { f(arena[al]()) }
