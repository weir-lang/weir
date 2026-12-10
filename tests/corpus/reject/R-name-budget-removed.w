// corpus.md §5.E R-name-budget-removed ❌ W-Name: `budget[c](n)` is no built-in: the built-in retirement budget was deleted, and deferred destruction is `std::retire::Reclaimer<T>`
// The name is an ordinary unknown function. Static only.
//~ ERROR W-Name @4
fn main[al: Alloc]() -> Int { let b = budget[al](4); 1 }
