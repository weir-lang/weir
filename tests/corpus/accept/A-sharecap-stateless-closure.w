// corpus.md §5.L.6 A-sharecap-stateless-closure ✅ R-ShareCap: R-migrate-closure-box-free with its handler stateless: the token of a handler with no fields is portable, so a closure made after a migration may use it (R-Migrate) (decision 6125)
// R-migrate-closure-box-free's program before decision 6125, whose rejection rested on the exclusive receiver alone: the handler declares no fields, so R-ShareCap clause 1 judges its token as a `shared` one's, and the run time enters it with no receiver loan or creating thread. R-migrate-closure-box-free keeps the rejection with a field.
//~ OUTCOME value 1

struct P: forget { x: Int }
handler MyFree[b: Free] for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn main[a: Alloc, f: Free]() -> Int {
    with fr = MyFree[f] {
        with io = WorkStealing { io.readable() };
        let g = || -> Unit { let b = new[a] P { x: 1 }; destroy b };
        g();
        1
    }
}
