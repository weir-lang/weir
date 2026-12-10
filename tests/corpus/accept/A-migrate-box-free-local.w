// corpus.md §5.O.8 A-migrate-box-free-local ✅ As R-migrate-box-free-token under `LocalExecutor` (policy `any`)

// the task never moves. Value 1, trace `free`. As R-migrate-box-free-token under `LocalExecutor` (policy `any`): the task never moves, so `fr` may be used after the suspension.
//~ OUTCOME value 1
//~ TRACE free
struct P: forget { x: Int }
handler MyFree[b: Free] for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn main[a: Alloc, f: Free]() -> Int {
    with fr = MyFree[f] {
        let b = new[a] P { x: 1 };
        with io = LocalExecutor { io.readable() };
        let m = b.x;
        destroy b;
        m
    }
}
