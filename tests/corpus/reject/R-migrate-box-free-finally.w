// corpus.md §5.O.8 R-migrate-box-free-finally ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `handler G[e: Free](b: Box[_] P) for X shared { … finally { let c = self.b; destroy c } }` installed as `G[fr](new[a] P { x: 1 })` around a suspension on `WorkStealing`. `finally` never names `e`, and frees through it after the body moved the task (migration monitor). `G`'s `finally` destroys the box it holds, which frees through its Δ_inst `e`, the exclusive `fr`, after the body moved the task. `finally` never names `e`.
//~ ERROR R-Migrate @13
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
effect X { tail op x() -> Unit; }
handler G[e: Free](b: Box[_] P) for X shared { tail x() { () } finally { let c = self.b; destroy c } }
fn main[a: Alloc, f: Free]() -> Unit { with mv = WorkStealing {
    with fr = MyFree[f](0) {
        with g = G[fr](new[a] P { x: 1 }) {
            shield { mv.readable() }
        }
    }
} }
