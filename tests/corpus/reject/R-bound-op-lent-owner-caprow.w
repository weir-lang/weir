// corpus.md §5.J R-bound-op-lent-owner-caprow ❌ R-HandOut, R-BoundSupply: a function within `names only {Alloc, Free, Gb}` allocates through the `&mut Arena` its `Gb` capability's op lends out of the handler's state, an arena over a backing whose clauses call a row-less extern (decision 10330)
// `HB`'s op result may reach its `a` field, so the instance carries the backing of the owner `a` holds as it would if its clauses allocated through it (R-BoundSupply clause 2): its clause row is closed over `Bk`'s, `{foreign}`, which `soft` excludes where `main` supplies `g`. Before, the row held only what `HB`'s clauses use. Unchecked, the effect-row monitor fires inside `rt`'s callee.
//~ ERROR R-HandOut @10
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Gb { tail op get() -> &mut Arena[_]; }
handler HB(mut a: Arena) for Gb { tail get() { &mut self.a } finally { let x = self.a; destroy x } }
limit soft = names only {Alloc, Free, Gb} ground {heap, block, halt};
fn place(q: &mut Arena) -> Int { let y = alloc_ref(*q, Q { x: 1 }); y.x }
fn rt[g: Gb]() -> Int within soft { place(g.get()) }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let a = arena[bk](); with g = HB(a) { rt[g]() } } }
