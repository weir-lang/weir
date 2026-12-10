// corpus.md §5.L.5 R-terminal-clause-suspends ❌ R-Conform

// A `terminal` clause performs a `linear` op of an outer capability before `p.abort()`: an S edge escapes it, and the perform of `fail` (edges ∅) inside an extern callback suspends across the foreign frame. A `terminal` clause takes an S edge through an outer capability: a perform of `fail` has edges ∅, so the suspension crosses the extern frame unseen. Unchecked, `effect-row` fires at `k2.park()`, the S edge leaving the clause (decision 7114), before foreign-unwind would see the suspension cross the extern frame.
//~ ERROR R-Conform @9
//~ UNCHECKED violation effect-row
effect Park { linear op park() -> Unit; }
handler P for Park { linear park() cont k { resume k(()) } }
effect Fail { terminal op fail() -> !; }
handler SuspendThenDie[k2: Park, p: Process] for Fail shared { terminal fail() { k2.park(); p.abort() } }
extern "C" fn sort_by(n: Int, cmp: fn(Int, Int) -> Int) -> Int { cmp(n, 1) }
fn main[p: Process]() -> Int {
    with pk = P {
        with f = SuspendThenDie[pk, p] {
            let cmp = |a: Int, b: Int| -> Int { f.fail() };
            sort_by(2, cmp)
        }
    }
}
//| handler SuspendThenDie[k2: Park, p: Process]: shared for Fail { terminal fail() { k2.park(); p.abort() } }
