// corpus.md §5.K.10 R-resume-callback-clause ❌ R-Envelope

// The clause resumes `k` with linear `v` live; the resumed body calls `g`, whose callback throws on one `coin()` path (linear monitor). The clause resumes `k` with linear `v` live, so the resumed body's call of `g` must not abort; the callback passed for `g` may throw (R-Envelope). Only the `coin()` path that throws reaches the violation.
//~ ERROR R-Envelope @10
//~ UNCHECKED violation linear
effect Park { once op park() -> Unit; }
struct Tok: linear { n: Int }
handler H[al: Alloc] for Park { once park() cont k { let v = Tok { n: 1 }; resume k(()); discard v } }
fn h[al: Alloc](g: fn() -> Unit) -> Unit { with p = H[al] { p.park(); g() } }
fn main[t: Throw, al: Alloc]() -> Int { h[al](|| -> Unit { if coin() { t.throw("x") } else { () } }); 0 }
//| handler H for Park { once park() cont k { let v = Tok { n: 1 }; resume k(()); discard v } }
//| fn h(g: fn() -> Unit) -> Unit { with p = H { p.park(); g() } }
