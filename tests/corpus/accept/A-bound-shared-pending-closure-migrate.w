// corpus.md §5.K.17 A-bound-shared-pending-closure-migrate ✅ A closure argument capturing `q` is pending while the next argument migrates

// its fact is its captured token's (`closure_cause`, also for pending operands), so `f` narrows `q` to `shared`, which `HQ` satisfies. Outcome value 3. (decision 126 mutation pass; kills `portable_cause`'s closure arm guard)
//~ OUTCOME value 3
effect Q { tail op q() -> Int; }
handler HQ for Q shared { tail q() { 2 } }
fn app2(g: fn() -> Int, n: Int) -> Int { g() +% n }
fn ws() -> Int { with io = WorkStealing { io.readable() }; 1 }
fn f[q: Q]() -> Int { app2(|| -> Int { q.q() }, ws()) }
fn main() -> Int { with q = HQ { f[q]() } }
