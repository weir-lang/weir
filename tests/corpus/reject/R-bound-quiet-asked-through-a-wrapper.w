// corpus.md §5.K.208 R-bound-quiet-asked-through-a-wrapper ❌ R-Bound: `hq` asks a quiet `Qg`; `Wrap` is as quiet as the one it wraps, and `Hq1` waits
// Found by breaking the self-hosted check: with a mutant of `asked` (supply.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Bound @14
//~ UNCHECKED outcome
effect Qg { tail op go() -> Unit; }
pub fn hq[c: Qg quiet]() -> Unit { c.go() }
handler Wrap[m: Qg] for Qg { tail go() { m.go() } }
fn fq[m: Qg]() -> Unit { with s = Wrap[m] { hq[s]() } }
effect Ps { once op pause() -> Unit; }
handler Now for Ps { once pause() cont k { resume k(()) } }
fn wait() -> Unit { with w = Now { w.pause() } }
handler Hq1 for Qg { tail go() { wait() } }
fn main() -> Int {
    with w4 = Hq1 { fq[w4]() };
    0
}
