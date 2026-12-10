// corpus.md §5.E R-bound-owner-generic-nested ❌ R-BoundSupply: an arena inside `W<W<Option<Arena>>>`, over a user backing whose clauses call a row-less extern, is handed by `&mut` to a function within `soft` that takes it out and allocates through it (decision 6444)
// Rewritten over an owner from the budget case R-budget-inline-generic-nested. The walk of a type keys each struct by its instance: keyed by its name alone it would skip the inner `W<Option<Arena>>` as the `W` already seen and carry nothing (R-BoundSupply clause 2). Unchecked, `effect-row` fires inside `g`.
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
struct W<T>: forget { x: T }
fn g(w: &mut W<W<Option<Arena>>>) -> Unit within soft { match replace(&mut w.x.x, None<Arena>()) { Some(e) => { let y = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let w = W<W<Option<Arena>>> { x: W<Option<Arena>> { x: Some<Arena>(arena[bk]()) } }; g(&mut w); 1 } }
