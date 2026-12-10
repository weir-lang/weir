// corpus.md §5.O.5 R-migrate-finally-own-cap ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// As R-migrate-finally-captures, where an exclusive `G`'s `finally[c] { c.x() }` enters its own clauses after the migration. Migration monitor.
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
effect X { tail op x() -> Unit; }
handler G(mut n: Int) for X { tail x() { self.n = self.n +% 1 } finally[c] { c.x() } }
fn main() -> Unit { with mv = WorkStealing {
    with g = G(0) {
        shield { mv.readable() }
    }
} }
