// corpus.md §5.O.8 A-migrate-box-free-inner ✅ As R-migrate-box-free-later with the box freed inside `with fr2 = MyFree[f] { … }`, installed after the migration on the thread the task moved to

// the lexical resolution picks `fr2`. Value 1, trace `free`. As R-migrate-box-free-later with the box freed under `fr2`, installed after the migration on the thread the task moved to: the lexical resolution picks `fr2`, not the left-behind `fr`.
//~ OUTCOME value 1
//~ TRACE free
struct P: forget { x: Int }
handler MyFree[b: Free] for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn main[a: Alloc, f: Free]() -> Int {
    with fr = MyFree[f] {
        with io = WorkStealing { io.readable() };
        with fr2 = MyFree[f] {
            let b = new[a] P { x: 1 };
            let m = b.x;
            destroy b;
            m
        }
    }
}
