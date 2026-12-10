// corpus.md §5.R.3 R-held-task-literal ❌ R-Held

// `task` given a closure literal: no perform site checked its captures for a task's placement. Static only. `task` takes only a `held` op parameter: a closure literal's captures were checked nowhere for a task's placement (R-Held).
//~ ERROR R-Held @7
effect Go { tail op go() -> Unit; }
handler G for Go shared cross {
    tail go() { let k = task(|| -> Unit { () }); resume k(()) }
}
fn main() -> Int { with g = G { g.go() }; 0 }
