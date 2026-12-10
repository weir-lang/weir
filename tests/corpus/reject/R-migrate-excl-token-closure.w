// corpus.md §5.L.6 R-migrate-excl-token-closure ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// A closure is as portable as the tokens it captures: `f` holds the exclusive `h` across the migration.
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
effect E { tail op ping() -> Unit; }
handler H(mut n: Int) for E { tail ping() { self.n = self.n +% 1 } }
fn main() -> Int { with mv = WorkStealing {
    with h = H(0) {
        let f = || -> Unit { h.ping() };
        shield { mv.readable() };
        f();
        1
    }
} }
//| fn main() -> Int {
//|     with h = H(0) {
//|         let f = || -> Unit { h.ping() };
//|         shield { mv.readable() };
//|         f();
//|         1
//|     }
//| }
