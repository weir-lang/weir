// corpus.md §5.K.17 A-bound-shared-closure-capture-migrate ✅ A closure capturing `q` is live across a migration

// `f` narrows `q` to `shared`. Outcome value 3. (decision 126 mutation pass; kills `closure_cause` → empty and its three `delete !`)
//~ OUTCOME value 3
effect Q { tail op q() -> Int; }
handler HQ for Q shared { tail q() { 2 } }
fn f[q: Q]() -> Int {
    let n = 1;
    let g = || -> Int { q.q() +% n };
    with io = WorkStealing { io.readable() };
    g()
}
fn main() -> Int { with q = HQ { f[q]() } }
