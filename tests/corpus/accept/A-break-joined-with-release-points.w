// corpus.md §5.K.163 A-break-joined-with-release-points ✅ R-Owner: the control-conformance oracle holds two `break`s out of one `with` to one loop, each releasing the loop body's arena where it leaves
// Decision 1660's survivor `v.at != at` → `==` in `close_exit_scopes`: the `break`s are joined at the loop, and past `H`'s `with` the scope holding `a` ends on the joined path. The first `break`'s point takes the release; the second's takes it on a copy (decision 1630). Under the mutant only the points equal to the first's took it, so the run's release of `a` at `break h.x()` was outside the checked graph (`unconformed[release]`). Value 1 on the default path, 2 on the other.
//~ OUTCOME value 1
//~ OUTCOMES value 1 | value 2
effect X { tail op x() -> Int; }
handler H for X { tail x() { 1 } }
fn main[al: Alloc]() -> Int {
    let n = loop {
        let a = arena[al]();
        with h = H {
            if coin() { break 2 } else { () };
            break h.x()
        }
    };
    n
}
