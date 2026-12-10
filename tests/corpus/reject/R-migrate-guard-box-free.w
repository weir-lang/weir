// corpus.md §5.O.8 R-migrate-guard-box-free ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// An `on_abort` block that allocates and destroys its own box guards a block that suspends on `WorkStealing` and may then throw. The guard in force frees through `fr` when the abort crosses it (migration monitor). The `on_abort` block allocates and destroys its own box: it frees through the exclusive `fr` when the abort after the migration crosses it. A guard in force uses the tokens its cleanup resolves.
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn main[a: Alloc, f: Free, t: Throw]() -> Int { with mv = WorkStealing {
    with fr = MyFree[f](0) {
        { shield { mv.readable() }; if coin() { t.throw("x") } else { () } } on_abort { let q = new[a] P { x: 1 }; destroy q };
        1
    }
} }
