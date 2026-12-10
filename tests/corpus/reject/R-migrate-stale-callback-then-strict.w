// corpus.md §5.K.17 R-migrate-stale-callback-then-strict ❌ R-Bound: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `fn run[a: Alloc, fr: Free](g: fn() -> Unit) -> Int { g(); shield { mv.readable() }; let b = new[a] P { x: 1 }; destroy b; 1 }`: the strict point after the callback call leaves `fr` behind unconditionally, so `run` infers `shared` for `fr`, which `MyFree` does not satisfy (decision 127; migration monitor). (kills `join_stale`'s upgrade of a callback-conditional entry)
//~ ERROR R-Bound @16
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn run[a: Alloc, fr: Free, mv: Io](g: fn() -> Unit) -> Int {
    g();
    shield { mv.readable() };
    let b = new[a] P { x: 1 };
    destroy b;
    1
}
fn main[a: Alloc, f: Free]() -> Int { with mv = WorkStealing {
    with fr = MyFree[f](0) { run[a, fr, mv](|| -> Unit { () }) }
} }
