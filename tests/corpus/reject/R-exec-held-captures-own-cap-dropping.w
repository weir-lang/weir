// corpus.md §5.R.3 R-exec-held-captures-own-cap-dropping ❌ R-Bound: `go` infers `ex: portable`, which an exclusive handler that never runs its tasks does not meet
//~ ERROR R-Bound @15
// A-exec-held-captures-own-cap under `Drop`, an exclusive non-`cross` handler whose `spawn` discards the task (R-Held clause 2 lets only a `cross` handler start one). Accepted before decision 1331, when `go` inferred `ex: local`: the precision decision 1331 trades (trace `dropped, go` then).
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
    once op pause() -> Unit;
}
handler Drop(tag: Int) for Exec {
    tail spawn(f: fn() -> Unit) { event("dropped") }
    once pause() cont k { resume k(()) }
}
fn child[ex: Exec]() -> Unit { ex.pause(); event("child") }
fn go[ex: Exec]() -> Unit { ex.spawn(|| -> Unit { child[ex]() }); event("go") }
fn main() -> Int {
    with ex = Drop(0) { go[ex]() };
    0
}
