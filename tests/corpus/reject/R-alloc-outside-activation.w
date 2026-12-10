// corpus.md §5.M.3 R-alloc-outside-activation ❌ R-Owner

// `s.alloc` is ambient only inside `with s { … }`; outside it the region is not active. Unchecked, the ambient monitor fires: `s.alloc` taken outside every `with s` activation is an inactive instance.
//~ ERROR R-Owner @7
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
fn main[al: Alloc]() -> Unit { let s = arena[al](); let b = new[s.alloc] P { x: 1 }; destroy b }
