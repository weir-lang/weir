// corpus.md §5.K.40 R-match-int-unknown-variant ❌ W-Type: a `match` on an `Int` with an arm naming no variant
// The scrutinee is not an enum (W-Type); an unknown variant is reported as W-Name only when the scrutinee is dead (`Never`). Unchecked, ill-formed. (kills `src/check/expr.rs:2439:33: replace match guard sty == Ty::Never with true in Checker<'p>::check_match`: W-Name at `Nope` too)
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main() -> Int {
    match 1 {
        Nope => 0
    }
}
