// corpus.md §5.O.8 A-migrate-box-free-before ✅ As R-migrate-box-free-token with `b` destroyed before the suspension

// nothing after it uses `fr`. Value 1, trace `free`. As R-migrate-box-free-token with `b` destroyed before the migration: nothing after it uses `fr`.
//~ OUTCOME value 1
//~ TRACE free
struct P: forget { x: Int }
handler MyFree[b: Free] for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn main[a: Alloc, f: Free]() -> Int {
    with fr = MyFree[f] {
        let b = new[a] P { x: 1 };
        let m = b.x;
        destroy b;
        with io = WorkStealing { io.readable() };
        m
    }
}
