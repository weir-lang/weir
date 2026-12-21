// corpus.md §5.K R-handout-trait-fielded-lends-field ❌ R-HandOut: a user handler with a field for a trait effect hands out, from an op declaring no origins, the `&mut` its `Box` field holds; `g`, handed it as a capability parameter, stores a borrow of its own local through the result
// A trait effect's op without declared origins lends only what its borrow-carrying parameters reach and, where the clause row lends, the Δ_inst states (R-HandOut clause 7), which is what code not knowing the handler assumes; this replaces decision 15323's skip. Borrow-liveness monitor (decision 15324's T1).
//~ ERROR R-HandOut @8
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect Tr<Self_> { tail op slot(s: &mut Self_) -> &mut &Int row {}; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler TH[fr: Free](k: Box[_] &mut &Int) for Tr<Int> { tail slot(s: &mut Int) { reb(*self.k) } finally { let b = self.k; destroy b } }
fn g[t: Tr<Int>]() -> Unit { let y = 5; let s = 0; let q = t.slot(&mut s); *q = &y; () }
fn main[al: Alloc, fr: Free]() -> Int { let z = 1; let r = &z; with t = TH[fr](new[al] (&mut r)) { g[t]() }; let w = 9; *r }
