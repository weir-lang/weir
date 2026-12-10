// corpus.md §5.T R-match-never-unknown-variant ❌ W-Name A `match` whose scrutinee is `!` still names declared variants: well-formedness does not depend on reachability (decision 407)
//~ ERROR W-Name @6
enum E: forget { A(Int), B }
fn main[t: Throw]() -> Int {
    match t.throw("x") {
        Bogus(y) => y
    }
}
