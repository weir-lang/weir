// corpus.md §5.K.17 R-migrate-stale-callback-loop ❌ R-Migrate

// `g()` before a loop leaves `fr` behind after `g`; the loop body adds `h`: the loop must iterate again, so `destroy b` pins `h` too (migration monitor). Unchecked, migration monitor. (decision 126 mutation pass; kills `join_stale`'s growth flag)
//~ ERROR R-Migrate @17
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn run[a: Alloc, fr: Free](g: fn() -> Unit, h: fn() -> Unit) -> Int {
    g();
    loop {
        let b = new[a] P { x: 1 };
        destroy b;
        h();
    }
}
fn main[a: Alloc, f: Free]() -> Int {
    with fr = MyFree[f](0) { with io = WorkStealing { run[a, fr](|| -> Unit { () }, || -> Unit { io.readable() }) } }
}
