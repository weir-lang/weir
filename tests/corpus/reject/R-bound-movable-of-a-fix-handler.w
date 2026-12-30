// corpus.md §5.K.17 R-bound-movable-of-a-fix-handler ❌ R-Bound: a `fix` handler's instance is not `movable` (R-Bound, decision 17058)
//~ ERROR R-Bound @14
//~ UNCHECKED outcome
effect Log {
    tail op log(x: Int) -> Int;
}
handler Here(n: Int) for Log fix {
    tail log(x: Int) { x +% self.n }
}
fn moves[l: Log movable](n: Int) -> Int {
    l.log(n)
}
fn main() -> Int {
    with g = Here(1) { moves[g](4) }
}
