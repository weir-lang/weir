// corpus.md §5.J A-bound-op-lent-int-beside-owner ✅ R-BoundSupply: a handler holds an arena beside an `Int` its op lends by `&mut`; a function within `names only {Gb}` writes the `Int`, the arena's backing calling a row-less extern (decision 10330)
// The op's result may reach no owner (`Shape::reaches_owner`), so the instance's clause row carries nothing of the arena field its clauses do not use: only `finally` releases it, at the `with`, outside `soft`. Value 2.
//~ OUTCOME value 2
extern "C" fn poke(a: Int) -> Int { a }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Gb { tail op get() -> &mut Int; }
handler HB(mut a: Arena, mut n: Int) for Gb { tail get() { &mut self.n } finally { let x = self.a; destroy x } }
limit soft = names only {Gb} ground {heap, block, halt};
fn rt(q: &mut Int) -> Int within soft { *q = *q +% 1; *q }
fn mk[g: Gb]() -> Int within soft { rt(g.get()) }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let a = arena[bk](); with g = HB(a, 1) { mk[g]() } } }
