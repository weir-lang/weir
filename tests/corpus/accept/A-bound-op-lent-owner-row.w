// corpus.md §5.J A-bound-op-lent-owner-row ✅ R-BoundSupply: R-bound-op-lent-owner-caprow's neighbour: `Bk`'s clauses run nothing beyond `up`, so the lent arena's backing row is within `rt`'s limit (decision 10330)
// `HB`'s clause row carries `Alloc` and `Bk`'s row, which `soft` admits. Value 1.
//~ OUTCOME value 1
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Gb { tail op get() -> &mut Arena[_]; }
handler HB(mut a: Arena) for Gb { tail get() { &mut self.a } finally { let x = self.a; destroy x } }
limit soft = names only {Alloc, Free, Gb} ground {heap, block, halt};
fn place(q: &mut Arena) -> Int { let y = alloc_ref(*q, Q { x: 1 }); y.x }
fn rt[g: Gb]() -> Int within soft { let q = g.get(); place(q) }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let a = arena[bk](); with g = HB(a) { rt[g]() } } }
