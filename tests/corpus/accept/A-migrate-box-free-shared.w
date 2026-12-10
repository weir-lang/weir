// corpus.md §5.O.8 A-migrate-box-free-shared ✅ As R-migrate-box-free-token with a `shared` `MyFree` whose Δ_inst is the root's portable `Free`

// its token may move with the task. Value 1, trace `free`.
//~ OUTCOME value 1
//~ TRACE free
struct P: forget { x: Int }
handler MyFree[b: Free] for Free region b shared { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn main[a: Alloc, f: Free]() -> Int {
    with fr = MyFree[f] {
        let b = new[a] P { x: 1 };
        with io = WorkStealing { io.readable() };
        let m = b.x;
        destroy b;
        m
    }
}
