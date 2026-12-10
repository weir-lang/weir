// corpus.md §5.L.6 A-sharecap-stateless-finally-abort ✅ R-ShareCap: R-migrate-finally-abort-path with its handler stateless: the token of a handler with no fields is portable, so it may be used after an abort path whose `finally` migrates (R-Migrate) (decision 6125)
// R-migrate-finally-abort-path's program before decision 6125, whose rejection rested on the exclusive receiver alone: the handler declares no fields, so R-ShareCap clause 1 judges its token as a `shared` one's, and the run time enters it with no receiver loan or creating thread. R-migrate-finally-abort-path keeps the rejection with a field.
//~ OUTCOME value 1

struct P: forget { x: Int }
handler MyFree[b: Free] for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
handler Catch for Throw shared { raise throw(m: Str) { event("caught") } }
handler M for Throw shared { raise throw(m: Str) { event("inner") } finally { with io = WorkStealing { io.readable() }; } }
fn main[a: Alloc, f: Free]() -> Int {
    with fr = MyFree[f] {
        with c = Catch { with m = M { c.throw("x") } };
        let b = new[a] P { x: 1 };
        destroy b;
        1
    }
}
