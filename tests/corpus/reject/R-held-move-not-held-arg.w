// corpus.md §5.R.3 R-held-move-not-held-arg ❌ R-Held

// A `move(…)` list on a closure literal bound to a local, not handed as a `held` argument: no task takes the closure, so dropping it leaves the moved linear `t` unconsumed (linear monitor).
//~ ERROR R-Held @9
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
fn main() -> Int {
    let t = Tok { n: 1 };
    let f = move(t on_abort { discard t }) || -> Unit { discard t };
    0
}
