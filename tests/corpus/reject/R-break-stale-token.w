// corpus.md §5.U R-break-stale-token ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration

// `break` out of a loop after `io.readable()` under `WorkStealing` carries `state.stale` to the loop exit, so destroying `b` under exclusive `MyFree` after the loop is rejected (R-Migrate).
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn main[a: Alloc, f: Free]() -> Int { with mv = WorkStealing {
    with fr = MyFree[f](0) {
        loop { shield { mv.readable() }; break };
        let b = new[a] P { x: 1 };
        destroy b;
        1
    }
} }
