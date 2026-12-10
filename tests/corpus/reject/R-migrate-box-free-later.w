// corpus.md §5.O.8 R-migrate-box-free-later ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// As R-migrate-box-free-token with the box allocated after the suspension: no value live there resolves `fr`, and the later `destroy` frees through it on the new thread (migration monitor). The box is allocated after the migration, so no value live there resolves `fr`; its `destroy` still frees through the exclusive `fr` on the new thread.
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn main[a: Alloc, f: Free]() -> Int { with mv = WorkStealing {
    with fr = MyFree[f](0) {
        shield { mv.readable() };
        let b = new[a] P { x: 1 };
        let m = b.x;
        destroy b;
        m
    }
} }
