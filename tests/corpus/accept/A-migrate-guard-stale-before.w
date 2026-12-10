// corpus.md §5.O.8 A-migrate-guard-stale-before ✅ As R-migrate-guard-stale-abort-path with the box made and destroyed before the `Catch`

// Nothing after the abort uses `fr`, so the guard's migration leaves nothing behind that is used. Trace `free`, `caught`.
struct P: forget { x: Int }
handler MyFree[b: Free] for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
handler Catch for Throw shared { raise throw(m: Str) { event("caught") } }
fn main[a: Alloc, f: Free]() -> Int {
    with fr = MyFree[f] {
        let b = new[a] P { x: 1 };
        destroy b;
        with c = Catch {
            c.throw("x") on_abort { with io = WorkStealing { io.readable() }; }
        };
        1
    }
}
