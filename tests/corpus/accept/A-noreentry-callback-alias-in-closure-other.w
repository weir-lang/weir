// corpus.md §5.M.3 A-noreentry-callback-alias-in-closure-other ✅ R-noreentry-callback-alias-in-closure's neighbour: the caller's closures enter another instance `r2`
// Decision 3044. The alias is handed to `r`, and the closures supplied for it enter only `r2`, so no clause of `r` is entered while `r` holds its receiver loan.
//~ EVERY value 0
effect Run { tail op run(f: fn() -> Unit) -> Unit; }
handler H for Run { tail run(f: fn() -> Unit) { f() } }
fn literal[r: Run](g: fn() -> Unit) -> Unit { let k = g; r.run(|| -> Unit { k() }) }
fn inner[q: Run](f: fn() -> Unit) -> Unit { q.run(f) }
fn callee[r: Run](g: fn() -> Unit) -> Unit { let k = g; inner[r](|| -> Unit { k() }) }
fn main() -> Int {
    with r = H {
        with r2 = H {
            literal[r](|| -> Unit { r2.run(|| -> Unit { event("in") }) });
            callee[r](|| -> Unit { r2.run(|| -> Unit { event("in") }) })
        }
    };
    0
}
