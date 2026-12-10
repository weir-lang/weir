// corpus.md §5.J R-bound-carrier-state-finally-handed-owner ❌ R-BoundSupply: a `finally` releasing a field's owner, which `mk` was handed by value in a struct, runs inside `within soft` with its `with` (decision 11380)
// The field's owner is `mk`'s parameter's, so its backing `bk` is the caller's: the `with` records the field's stand-in in its effect (`check_with`'s `state_carried`, `Carried::brought`), which nothing holds within `soft` here (clause 4). Unchecked, `effect-row` fires at `bk`'s `free`, which calls a row-less extern. Pins the `brought` branch, which the mutation pass of decision 11380 found unpinned: without it the r10817 hunt accepts 512 firing programs, all `finally` routes.
//~ ERROR R-BoundSupply @12
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
struct Wf<T>: destruct { c: T }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Kc} ground {heap, block, halt, diverge};
effect Kc { tail op go() -> Unit; }
handler Hf(mut w: Wf<Arena>) for Kc { tail go() { () } finally { let w = self.w; destroy w } }
fn mk(w: Wf<Arena>) -> Unit { within soft { with kc = Hf(w) { kc.go() } } }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let a = arena[bk](); let y = alloc_ref(a, Q { x: 1 }); mk(Wf<Arena> { c: a }); 1 } }
