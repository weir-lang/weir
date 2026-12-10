// corpus.md §5.J A-bound-op-lent-owner-clause-uses ✅ R-BoundSupply: R-bound-op-lent-owner-caprow's neighbour whose op's clause also allocates through the arena it lends: the field is used and lent at once, and its backing, which runs nothing beyond `up`, is entered once (decision 10330)
// The instance's backings are those of the fields its clauses use joined with those its ops lend; `HB`'s clause row carries `Bk`'s, which `soft` admits. The run's backing steps fall where the check entered the backing (control conformance). Value 2.
//~ OUTCOME value 2
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Gb { tail op get() -> &mut Arena[_]; }
handler HB(mut a: Arena) for Gb { tail get() { let y = alloc_ref(self.a, Q { x: 1 }); &mut self.a } finally { let x = self.a; destroy x } }
limit soft = names only {Alloc, Free, Gb} ground {heap, block, halt};
fn place(q: &mut Arena) -> Int { let y = alloc_ref(*q, Q { x: 2 }); y.x }
fn rt[g: Gb]() -> Int within soft { let q = g.get(); place(q) }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let a = arena[bk](); with g = HB(a) { rt[g]() } } }
