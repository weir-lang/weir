// corpus.md §5.K.17 A-bound-shield-call-kinds ✅ Inside `shield`, the call's A edge comes from `e.b` only (`e.a` is a shielded `once`)

// `g` narrows `b` to `tail`, not `a`. Outcome value (). (decision 126 mutation pass; kills `kinds_cause`'s first two `&&` → `||`)
//~ OUTCOME value ()
struct Tok: linear {}
fn finish(t: Tok) -> Unit { discard t }
effect E { once op a() -> Unit; fallible op b() -> Int; }
handler HE for E { once a() cont k { resume k(()) } tail b() { 1 } }
fn use_[e: E]() -> Unit { e.a() }
fn g[e: E]() -> Unit { let t = Tok {}; shield { use_[e]() }; finish(t) }
fn main() -> Unit { with e = HE { g[e]() } }
