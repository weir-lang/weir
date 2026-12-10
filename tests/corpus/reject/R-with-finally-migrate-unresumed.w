// corpus.md §5.K.24 R-with-finally-migrate-unresumed ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// `Gm`'s `finally` performs `e.ping()`, whose migration fact (`e.ping migrates inline`) is empty at this `with`, where `HEp` never migrates; it resumes nothing, so the handled body's migration under `io` is not the `finally`'s and no R-Migrate is reported at the `with` itself, only the two at `io.readable()` (migration monitor). Only a resume envelope's migration stands for the handled body's (`Eff::rename`). (kills `src/check/eff.rs:846:28: replace match guard why.iter().any(resume_moves) with true in Eff::rename`)
//~ ERROR R-Migrate @13
//~ UNCHECKED violation migration
effect Ep { tail op ping() -> Unit; }
handler HEp(mut n: Int) for Ep { tail ping() { self.n = self.n +% 1 } }
effect Xe { tail op x() -> Unit; }
handler Gm[e: Ep] for Xe shared { tail x() { () } finally { e.ping() } }
fn main[alloc: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let v = rc[alloc](7);
    with h = HEp(0) {
        with g = Gm[h] {
            shield { mv.readable() }
        }
    };
    let x = *v; destroy v; x
} }
