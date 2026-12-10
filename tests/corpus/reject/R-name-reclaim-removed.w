// corpus.md §5.E R-name-reclaim-removed ❌ W-Name: `reclaim(p)` is no built-in: a reclaimer is `std::retire::Reclaimer<T>`, whose `reclaim` is a method
// The name is an ordinary unknown function. Static only.
//~ ERROR W-Name @4
fn main() -> Int { let x = 1; reclaim(&mut x); 1 }
