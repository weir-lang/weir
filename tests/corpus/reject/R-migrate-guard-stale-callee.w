// corpus.md §5.O.8 R-migrate-guard-stale-callee ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// Decision 291: the migrating guard of R-migrate-guard-stale-abort-path inside `g`. The guard's effect is the guarded expression's on its abort paths, so `g` may migrate and the call is a migration point (migration monitor).
//~ ERROR R-Migrate @15
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
handler Catch for Throw shared { raise throw(m: Str) { event("caught") } }
fn g[t: Throw, mv: Io]() -> Unit {
    t.throw("x") on_abort { shield { mv.readable() }; }
}
fn main[a: Alloc, f: Free]() -> Int { with mv = WorkStealing {
    with fr = MyFree[f](0) {
        with c = Catch {
            g[c, mv]()
        };
        let b = new[a] P { x: 1 };
        destroy b;
        1
    }
} }
