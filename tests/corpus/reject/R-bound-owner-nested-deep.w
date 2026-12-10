// corpus.md §5.E R-bound-owner-nested-deep ❌ R-BoundSupply: an arena nine structs deep, over a user backing whose clauses call a row-less extern, is handed by `&mut` to a function within `soft` that takes it out and allocates through it (decision 6444)
// Rewritten over an owner from the budget case R-budget-inline-nested-deep, whose walk stopped at depth 8: the type walk now visits each instance once, however deep (R-BoundSupply clause 2). Unchecked, `effect-row` fires inside `g`.
//~ ERROR R-BoundSupply @19
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
struct S9: forget { a: Option<Arena> }
struct S8: forget { s: S9 }
struct S7: forget { s: S8 }
struct S6: forget { s: S7 }
struct S5: forget { s: S6 }
struct S4: forget { s: S5 }
struct S3: forget { s: S4 }
struct S2: forget { s: S3 }
struct S1: forget { s: S2 }
fn g(h: &mut S1) -> Unit within soft { match replace(&mut h.s.s.s.s.s.s.s.s.a, None<Arena>()) { Some(e) => { let y = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let h = S1 { s: S2 { s: S3 { s: S4 { s: S5 { s: S6 { s: S7 { s: S8 { s: S9 { a: Some<Arena>(arena[bk]()) } } } } } } } } }; g(&mut h); 1 } }
