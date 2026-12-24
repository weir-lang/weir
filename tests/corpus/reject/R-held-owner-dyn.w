// corpus.md §5.K.33 R-held-owner-dyn ❌ R-Dyn: a boxed closure drops a parameter holding an arena: its row has no `Free` for it
// As a bare arena's (decisions 15980, 15985). Static only.
//~ ERROR R-Dyn @7
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
fn main[al: Alloc]() -> Int { let f = dyn[al] |h: Op| -> Int { h.n }; let n = f(Op { a: mk[al](), n: 3 }); destroy f; n }
