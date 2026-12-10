// corpus.md §5.O.8 R-migrate-guard-stale-abort-path ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// Decision 291: R-migrate-stale-abort-path with the migration moved into an `on_abort` block of the `throw` (the fuzzer's `stmt-guard@move`). The guard runs on the abort path, so the abort reaches `Catch` on the thread `WorkStealing` moved to, and the box after it frees through the exclusive `fr` there (migration monitor). What the guard's migration leaves behind is left behind on every abort path that runs it.
//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
handler Catch for Throw shared { raise throw(m: Str) { event("caught") } }
fn main[a: Alloc, f: Free]() -> Int { with mv = WorkStealing {
    with fr = MyFree[f](0) {
        with c = Catch {
            c.throw("x") on_abort { shield { mv.readable() }; }
        };
        let b = new[a] P { x: 1 };
        destroy b;
        1
    }
} }
