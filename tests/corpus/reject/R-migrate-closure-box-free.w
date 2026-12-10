// corpus.md §5.O.8 R-migrate-closure-box-free ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `let g = || -> Unit { let b = new[a] P { x: 1 }; destroy b }` made after the suspension and called: the closure captures `fr` without naming it (migration monitor). A closure made after the migration frees its box through the exclusive `fr`, which it captures without naming it.
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn main[a: Alloc, f: Free]() -> Int { with mv = WorkStealing {
    with fr = MyFree[f](0) {
        shield { mv.readable() };
        let g = || -> Unit { let b = new[a] P { x: 1 }; destroy b };
        g();
        1
    }
} }
