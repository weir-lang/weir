// corpus.md §5.K.17 R-migrate-stale-callback-union-then ❌ R-Migrate

// As R-migrate-stale-callback-union with `g` migrating instead (decision 127; migration monitor). (kills `join_stale`'s union of callback sets)
//~ ERROR R-Migrate @15
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn run[a: Alloc, fr: Free](g: fn() -> Unit, h: fn() -> Unit) -> Int {
    if coin() { g() } else { h() };
    let b = new[a] P { x: 1 };
    destroy b;
    1
}
fn main[a: Alloc, f: Free]() -> Int {
    with fr = MyFree[f](0) { with io = WorkStealing { run[a, fr](|| -> Unit { io.readable() }, || -> Unit { () }) } }
}
