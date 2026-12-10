// corpus.md §5.E R-bound-owner-struct-byval ❌ R-BoundSupply: a struct holding an arena over a user backing whose clauses call a row-less extern is handed by value to a function within `soft`, which takes it apart and allocates through the arena (decision 6443)
// Rewritten over an owner from the budget case R-budget-inline-struct-byval: a moved argument's origins are what it holds, so the owners it brings are read off its type, through fields (`carrier_shape`), and its backing's row is not within `soft` (R-BoundSupply clause 2). Unchecked, `effect-row` fires inside `g`.
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
struct HB: forget { a: Arena, n: Int }
fn g(h: HB) -> Int within soft { match h { HB(a, n) => { let y = alloc_ref(a, Q { x: 1 }); destroy a; n } } }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let h = HB { a: arena[bk](), n: 1 }; g(h) } }
