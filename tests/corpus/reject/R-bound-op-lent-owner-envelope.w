// corpus.md §5.J R-bound-op-lent-owner-envelope ❌ R-HandOut, R-BoundSupply: a closure supplied for a callback typed `within soft` allocates through the `&mut Arena` its maker's `Gb` capability's op lends out of the handler's state, over a backing whose clauses call a row-less extern (decision 10330)
// The closure runs the backing of an owner `mk` was handed and does not see (R-BoundSupply clause 4), which nothing holds within `soft` where `mk` is not itself within it. Before, `g`'s state lent nothing: its op's result holds no budget. Unchecked, the effect-row monitor fires inside the callback.
//~ ERROR R-HandOut @10
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Gb { tail op get() -> &mut Arena[_]; }
handler HB(mut a: Arena) for Gb { tail get() { &mut self.a } finally { let x = self.a; destroy x } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn inner(f: fn() -> Int within soft) -> Int within soft { f() }
fn run(f: fn() -> Int within soft) -> Int { inner(f) }
fn mk[g: Gb]() -> Int { let q = g.get(); run(|| -> Int { let y = alloc_ref(*q, Q { x: 1 }); y.x }) }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let a = arena[bk](); with g = HB(a) { mk[g]() } } }
