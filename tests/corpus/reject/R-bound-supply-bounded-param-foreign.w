// corpus.md §5.J R-bound-supply-bounded-param-foreign ❌ R-BoundSupply: a function within `wide`, which admits `foreign`, hands its `Alloc` parameter to a callee `within soft`, and `main` supplies a user `Alloc` whose clause calls a row-less extern (decision 10901)
// `mk`'s `a` is inferred `soft`'s row within `wide`'s; the supplied `bk`'s clause row holds `foreign`, which `wide` admits and that row does not. Unchecked, `effect-row` fires at the extern call inside `rt`.
//~ ERROR R-BoundSupply @12
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit wide = names only {Alloc, Free} ground {heap, block, halt, foreign};
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn rt[a: Alloc]() -> Unit within soft { let b = new[a] Q { x: 1 }; destroy[a] b }
fn mk[a: Alloc]() -> Unit within wide { rt[a]() }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { mk[bk]() }; 1 }
