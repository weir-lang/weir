// corpus.md §5.J R-bound-op-lent-owner-unseen ❌ R-HandOut, R-BoundSupply: an unlimited function hands a function within `names only {Alloc, Free}` the `&mut Arena` its `Gb` capability's op lends out of the handler's state, an arena over a backing whose clauses call a row-less extern (decision 10330)
// `mk` was handed `g`, so the arena `g.get()` lends is out of its view (R-BoundSupply clause 4), as a parameter's referent is: `rt` enters its backing, so `mk` must itself be within `soft`. Before, only an op whose result may reach a *budget* lent its state (`LocalInfo::lent`), and `mk` saw nothing it brought. Unchecked, the effect-row monitor fires inside `rt`.
//~ ERROR R-HandOut @10
//~ ERROR R-BoundSupply @13
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Gb { tail op get() -> &mut Arena[_]; }
handler HB(mut a: Arena) for Gb { tail get() { &mut self.a } finally { let x = self.a; destroy x } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn rt(q: &mut Arena) -> Int within soft { let y = alloc_ref(*q, Q { x: 1 }); y.x }
fn mk[g: Gb]() -> Int { let q = g.get(); rt(q) }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let a = arena[bk](); with g = HB(a) { mk[g]() } } }
