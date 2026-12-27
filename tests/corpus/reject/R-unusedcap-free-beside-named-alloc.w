// corpus.md §5.K.207 R-unusedcap-free-beside-named-alloc ❌ R-UnusedCap: a `Free` beside the `Alloc` that every `destroy` names is never used
// `destroy[al]` gives the storage back by `al`. (decision 16724).
//~ ERROR R-UnusedCap @4
fn main[al: Alloc, fr: Free]() -> Int { let d = rc[al](1); destroy[al] d; 1 }
