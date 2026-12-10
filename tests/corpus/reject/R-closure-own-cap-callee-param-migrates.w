// corpus.md §5.C R-closure-own-cap-callee-param-migrates ❌ R-Migrate: a callee that supplies its own executor parameter for a closure's suspends through it, so the caller's `strict` executor may move the task at the call
// `run` hands the closure its `q`, which `main` supplies as `WorkStealing`'s `io`: the closure's wait through `i` may resume on another thread with `c` live (migration monitor; decision 1020's boundary).
//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
fn run[q: Io](f: fn[i: Io]() -> Int) -> Int { f[q]() }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with io = WorkStealing {
        let c = rc[alloc](1);
        let v = run[io](fn[i: Io] || -> Int { i.readable(); 2 }) on_abort { destroy c };
        let x = *c;
        destroy c;
        v +% x
    }
}
