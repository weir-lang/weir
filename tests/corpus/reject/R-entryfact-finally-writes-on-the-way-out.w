// corpus.md §5.K.208 R-entryfact-finally-writes-on-the-way-out ❌ R-EntryFact: the abort passes `Fw`, whose `finally` writes `y.v`, before the cleanup relies on what was known of `p.v`
// Found by breaking the self-hosted check: without what `exits_from` (prove.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
fn need(x: Int) -> Int requires x < 10 { x }
struct K: forget copy { v: Int }
effect E { tail op e() -> Int; }
handler Fw<r: region>(y: Ref[r] K) for E { tail e() { 1 } finally { let y = self.y; y.v = 99; } }
handler Ct for Throw { raise throw(m: Str) { 0 } }
fn may[t: Throw](k: Int) -> Int { if k < 3 { t.throw("no") } else { k } }
fn main[al: Alloc]() -> Int { let a = arena[al](); let y = alloc_ref(a, K { v: 3 }); let p = &*y; with t = Ct { if p.v < 10 { { with h = Fw(y) { may[t](1) } } on_abort { let z = need(p.v); } } else { 0 } } }
