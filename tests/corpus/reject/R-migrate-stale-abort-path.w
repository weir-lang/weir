// corpus.md §5.K.17 R-migrate-stale-abort-path ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `with c = Catch { shield { mv.readable() }; c.throw("x") }` (a `shared` `Catch`), then a box made and destroyed under an exclusive `MyFree`: the only path past the `Catch` is the abort, which carries the tokens the migration left behind (decision 127; migration monitor). (kills `src/check/edges.rs:649:13: delete field stale from struct Flow expression in Checker<'p>::unwind`)
//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
handler Catch for Throw shared { raise throw(m: Str) { event("caught") } }
fn main[a: Alloc, f: Free]() -> Int { with mv = WorkStealing {
    with fr = MyFree[f](0) {
        with c = Catch {
            shield { mv.readable() };
            c.throw("x")
        };
        let b = new[a] P { x: 1 };
        destroy b;
        1
    }
} }
