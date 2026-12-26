// corpus.md §5.K.208 R-nomove-a-capability-as-an-atomics-place ❌ R-NoMove, R-UnusedCap: `fetch_add(t, …)` is given a capability where it takes an atomic: told as that and as a capability never used, and not also as a value of a wrong type
// Found by breaking the self-hosted check: with a mutant of `cell` (builtin.weir) it told otherwise, and no other case showed it.
//~ ERROR R-NoMove @7
//~ ERROR R-UnusedCap @7
//~ UNCHECKED outcome
effect Tick { tail op tick() -> Unit; }
fn f[t: Tick]() -> Unit { let o = fetch_add(t, 1, SeqCst); }
fn main() -> Int { 0 }
