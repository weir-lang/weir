// corpus.md §5.V R-prelude-alloc-redeclared ❌ W-Name
// A user `effect Alloc` whose `alloc` returns `Bool` replaced the prelude's in the checker, but the root still supplies the prelude's `Alloc`, whose `alloc` returns `()` (decision 245; ill-formed run).
//~ ERROR W-Name @5
//~ UNCHECKED ill-formed
effect Alloc { tail op alloc(n: Int) -> Bool; }
fn main[a: Alloc]() -> Int { if a.alloc(3) { 1 } else { 2 } }
