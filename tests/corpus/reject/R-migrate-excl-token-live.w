// corpus.md §5.L.6 R-migrate-excl-token-live ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// An exclusive receiver's token is thread-affine (R-ShareCap): `h` is used after `WorkStealing` may move the task.
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
effect E { tail op ping() -> Unit; }
handler H(mut n: Int) for E { tail ping() { self.n = self.n +% 1 } }
fn main() -> Int { with mv = WorkStealing {
    with h = H(0) {
        shield { mv.readable() };
        h.ping();
        1
    }
} }
//| fn main() -> Int {
//|     with h = H(0) {
//|         shield { mv.readable() };
//|         h.ping();
//|         1
//|     }
//| }
