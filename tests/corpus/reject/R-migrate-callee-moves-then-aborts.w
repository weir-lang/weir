// corpus.md §5.O.8 R-migrate-callee-moves-then-aborts ❌ R-Migrate, R-Bound: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// Decision 291: `g` migrates, then throws, and never returns: the only path past the call is its abort, which reaches `Catch` on the new thread (migration monitor). A point that migrates and aborts leaves its tokens behind on its abort paths too.
//~ ERROR R-Bound @17
//~ ERROR R-Migrate @17
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
handler Catch for Throw shared { raise throw(m: Str) { event("caught") } }
fn g[t: Throw, mv: Io]() -> ! {
    shield { mv.readable() };
    t.throw("x")
}
fn main[a: Alloc, f: Free]() -> Int { with mv = WorkStealing {
    with fr = MyFree[f](0) {
        with c = Catch {
            g[c, mv]()
        };
        let b = new[a] P { x: 1 };
        destroy b;
        1
    }
} }
