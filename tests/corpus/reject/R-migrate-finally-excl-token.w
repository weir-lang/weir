// corpus.md §5.O.5 R-migrate-finally-excl-token ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// As R-migrate-finally-captures, where `handler G[e: E] for X shared { … finally { e.ping() } }` is given an exclusive `H`: the Δ_inst token `finally` uses is affine. Migration monitor.
//~ ERROR R-Migrate @13
//~ UNCHECKED violation migration
effect E { tail op ping() -> Unit; }
handler H(mut n: Int) for E { tail ping() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: E] for X shared { tail x() { () } finally { e.ping() } }
fn main() -> Unit { with mv = WorkStealing {
    with h = H(0) {
        with g = G[h] {
            shield { mv.readable() }
        }
    }
} }
