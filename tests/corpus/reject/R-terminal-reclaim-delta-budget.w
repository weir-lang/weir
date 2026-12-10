// corpus.md §5.O.6 R-terminal-reclaim-delta-budget ❌ R-Bound: a `terminal` clause installs a handler over its Δ_inst `Lp` whose state holds a `D`, destroyed by its `finally` with that `Lp`, and `main` supplies a handler whose clause loops (decision 6842)
// The `with`'s end runs `D`'s glue, which performs through `l` as a perform in the clause would: its possible `diverge` is the clause's, so inference narrows `l` to `terminates` (R-Conform clause 6, R-Bound), which `LpF` does not meet. Unchecked, the run loops inside the clause (fuel).
//~ ERROR R-Bound @17
//~ UNCHECKED inconclusive fuel
effect Lp { tail op lp(n: Int) -> Unit; }
handler LpF for Lp shared { tail lp(n: Int) { loop { } } }
struct D: destruct { n: Int } drop[l: Lp] { l.lp(self.n) }
effect K { tail op k() -> Unit; }
handler Keep[l: Lp](d: D) for K { tail k() { () } finally { let d = self.d; destroy d } }
effect Die { terminal op die() -> !; }
handler Fail[pr: Process, l: Lp] for Die {
    terminal die() {
        with k = Keep[l](D { n: 1 }) { k.k() };
        pr.abort()
    }
}
fn main[pr: Process]() -> Unit { with l = LpF { with f = Fail[pr, l] { f.die() } } }
