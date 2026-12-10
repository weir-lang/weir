// corpus.md §5.O.8 R-migrate-shadowed-token ❌ R-Migrate, W-Name: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `let x = { let h = 5; shield { mv.readable() }; h }; h.ping()`, `h` an exclusive capability. At the suspension the local `h` shadows the capability, which later code names again (migration monitor). Since decision 271 a local spelled like a capability of its unit is also W-Name.
//~ ERROR R-Migrate @11
//~ ERROR W-Name @11
//~ UNCHECKED violation migration
effect E { tail op ping() -> Unit; }
handler H(mut n: Int) for E { tail ping() { self.n = self.n +% 1 } }
fn main() -> Int { with mv = WorkStealing {
    with h = H(0) {
        let x = { let h = 5; shield { mv.readable() }; h };
        h.ping();
        x
    }
} }
