// corpus.md §5.K.17 R-migrate-stale-callback-union ❌ R-Migrate

// `if coin() { g() } else { h() }; let b = new[a] P { x: 1 }; destroy b` in `run[a, fr](g, h)`, with `h` suspending on `WorkStealing`: both pins carry `fr` (decision 127; migration monitor). (kills `join_stale`'s union of callback sets) Either callback may be the migration point before `destroy b`: both pins carry `fr`, and `h` migrates. (kills join_stale's union)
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
    with fr = MyFree[f](0) { with io = WorkStealing { run[a, fr](|| -> Unit { () }, || -> Unit { io.readable() }) } }
}
