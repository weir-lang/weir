// corpus.md §5.E R-bound-owner-within-callee ❌ R-BoundSupply: a `within realtime` block hands a local arena over the root `Alloc` by `&mut` to an unlimited callee that allocates through it (decision 6443)
// Rewritten over an owner from the budget case R-budget-inline-within-callee, which was R-Residual. The callee's summary enters the arena's backing, which the block runs charging nothing, so the block holds it by its atom and clause row `{heap, block}`, outside `realtime` (R-BoundSupply clauses 2, 7). Unchecked, `effect-row` fires inside the block.
//~ ERROR R-BoundSupply @7
//~ UNCHECKED violation effect-row
struct Node: forget { key: Int }
fn helper(a: &mut Arena) -> Unit { let q = alloc_ref(*a, Node { key: 1 }); () }
fn main[al: Alloc]() -> Unit { let a = arena[al](); within realtime { helper(&mut a) } }
