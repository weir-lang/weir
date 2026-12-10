// corpus.md §5.O.8 A-migrate-finally-abort-path-before ✅ As R-migrate-finally-abort-path with the box made and destroyed before the `Catch`

// Trace `free`, `caught`.
struct P: forget { x: Int }
handler MyFree[b: Free] for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
handler Catch for Throw shared { raise throw(m: Str) { event("caught") } }
handler M for Throw shared { raise throw(m: Str) { event("inner") } finally { with io = WorkStealing { io.readable() }; } }
fn main[a: Alloc, f: Free]() -> Int {
    with fr = MyFree[f] {
        let b = new[a] P { x: 1 };
        destroy b;
        with c = Catch { with m = M { c.throw("x") } };
        1
    }
}
