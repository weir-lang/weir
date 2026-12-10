// corpus.md §5.J A-bound-op-lent-owner-bounded-maker ✅ R-BoundSupply: R-bound-op-lent-owner-unseen's neighbour: the function handed `g` itself runs within `soft`, so its caller holds the lent arena's backing, whose clauses run nothing beyond `up` (decision 10330)
// `mk` is limited within `soft`, so what `g.get()` brings out of its view is its callers' (R-BoundSupply clause 4); at `main`'s supply, `HB`'s clause row carries `Bk`'s, which `soft` admits. Value 1.
//~ OUTCOME value 1
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Gb { tail op get() -> &mut Arena[_]; }
handler HB(mut a: Arena) for Gb { tail get() { &mut self.a } finally { let x = self.a; destroy x } }
limit soft = names only {Alloc, Free, Gb} ground {heap, block, halt};
fn rt(q: &mut Arena) -> Int within soft { let y = alloc_ref(*q, Q { x: 1 }); y.x }
fn mk[g: Gb]() -> Int within soft { let q = g.get(); rt(q) }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let a = arena[bk](); with g = HB(a) { mk[g]() } } }
