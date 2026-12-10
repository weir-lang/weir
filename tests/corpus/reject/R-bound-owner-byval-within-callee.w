// corpus.md §5.E R-bound-owner-byval-within-callee ❌ R-BoundSupply: a `within realtime` block hands a local arena over the root `Alloc` by value to an unlimited callee that allocates through it and returns it (decision 6443)
// Rewritten over an owner from the budget case R-budget-inline-byval-within-callee, which was R-Residual. The call enters the backing of the arena it moves (the callee's summary), which the block runs charging nothing, so it is held by its atom and clause row (R-BoundSupply clauses 2, 7), as R-bound-owner-within-callee's borrow is. Unchecked, `effect-row` fires inside the block.
//~ ERROR R-BoundSupply @7
//~ UNCHECKED violation effect-row
struct Node: forget { key: Int }
fn g(a: Arena) -> Arena { let q = alloc_ref(a, Node { key: 1 }); a }
fn main[al: Alloc]() -> Unit { let a = arena[al](); let a2 = within realtime { g(a) }; () }
