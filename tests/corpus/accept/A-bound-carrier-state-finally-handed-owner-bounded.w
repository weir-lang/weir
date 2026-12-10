// corpus.md §5.J A-bound-carrier-state-finally-handed-owner-bounded ✅ R-BoundSupply: R-bound-carrier-state-finally-handed-owner's neighbour, `mk` itself within `soft` over a backing whose clauses run nothing beyond `up` (decision 11380)
// `mk`'s callers hold the backing it was handed (clause 4), and `bk`'s closed row is within `soft` where `main` hands the arena to `mk`. Value 1.
//~ OUTCOME value 1
struct Q: forget copy { x: Int }
struct Wf<T>: destruct { c: T }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Kc} ground {heap, block, halt, diverge};
effect Kc { tail op go() -> Unit; }
handler Hf(mut w: Wf<Arena>) for Kc { tail go() { () } finally { let w = self.w; destroy w } }
fn mk(w: Wf<Arena>) -> Unit within soft { within soft { with kc = Hf(w) { kc.go() } } }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let a = arena[bk](); let y = alloc_ref(a, Q { x: 1 }); mk(Wf<Arena> { c: a }); 1 } }
