// corpus.md §5.R.4 R-shared-plain-write-migrate ❌ R-Migrate

// Was A-migrate-shared-token-live ✅ (decision 133): `H` writes `self.n` plainly, so its token is affine and may not be live across a `WorkStealing` migration. One task touches `h`, so no run races (static only), as R-migrate-excl-token-live. Was A-migrate-shared-token-live (decision 133): `H` writes `self.n` plainly, so its token is affine (R-SharedState) and may not be live across a `WorkStealing` migration (R-Migrate). One task touches `h`, so no run races (static only), as R-migrate-excl-token-live.
//~ ERROR R-Migrate @9
effect E { tail op ping() -> Unit; }
handler H(mut n: Int) for E shared { tail ping() { self.n = self.n +% 1 } }
fn main() -> Int {
    with h = H(0) {
        with io = WorkStealing { io.readable() };
        h.ping();
        1
    }
}
