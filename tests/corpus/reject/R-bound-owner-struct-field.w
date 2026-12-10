// corpus.md §5.E R-bound-owner-struct-field ❌ R-BoundSupply: an arena in a struct field, over a user backing whose clauses call a row-less extern, is handed by `&mut` to a function within `soft`, which takes it out, allocates through it and destroys it (decision 6443)
// Rewritten over an owner from the budget case R-budget-inline-struct-field. The argument's type is not an owner's, but the owner it holds brings its backing, whose clause row `{foreign}` `soft` excludes, wherever the callee enters it (R-BoundSupply clause 2). Unchecked, `effect-row` fires inside `g`.
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
struct HB: forget { a: Option<Arena>, n: Int }
fn g(h: &mut HB) -> Unit within soft { match replace(&mut h.a, None<Arena>()) { Some(e) => { let y = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let h = HB { a: Some<Arena>(arena[bk]()), n: 1 }; g(&mut h); h.n } }
