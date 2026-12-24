// corpus.md §5.K.33 R-held-owner-limit ❌ R-Residual: a function whose limit excludes `Free` drops a parameter holding an arena, which gives its chunks back
// As a bare arena's (decisions 15980, 15985). Static only.
//~ ERROR R-Residual @7
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
fn eat(h: Op) -> Int within names only {} ground {} { 2 }
fn main[al: Alloc]() -> Int { eat(Op { a: mk[al](), n: 1 }) }
