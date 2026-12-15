// corpus.md §5.J R-bound-op-lent-owner-generic ❌ R-HandOut, R-BoundSupply: R-bound-op-lent-owner-caprow over a generic handler `HB<T>` whose op lends its `T` field, installed at `T = Option<Arena>`, the arena over a backing whose clauses call a row-less extern (decision 10330)
// The `with` judges the fields and the op's result as it instantiates them: `Option<Arena>` reaches an owner, so the lent field's backing `Bk` is in the instance's clause row, `{foreign}`, which `soft` excludes where `main` supplies `g`. Unchecked, the effect-row monitor fires inside `rt`'s callee.
//~ ERROR R-HandOut @10
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Gb<T> { tail op get() -> &mut T; }
handler HB<T>(mut a: T) for Gb<T> { tail get() { &mut self.a } finally { let x = self.a; destroy x } }
limit soft = names only {Alloc, Free, Gb} ground {heap, block, halt};
fn take(q: &mut Option<Arena>) -> Unit { match replace(&mut *q, None<Arena>()) { Some(e) => { let y = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }
fn rt[g: Gb<Option<Arena>>]() -> Unit within soft { take(g.get()) }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { with g = HB<Option<Arena>>(Some<Arena>(arena[bk]())) { rt[g]() } }; 1 }
