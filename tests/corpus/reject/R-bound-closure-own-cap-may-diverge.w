// corpus.md §5.K.17 R-bound-closure-own-cap-may-diverge ❌ R-Bound: a closure gives its own capability, whose type says nothing of `terminates`, where that is asked (R-Bound, decision 17055)
//~ ERROR R-Bound @14
//~ UNCHECKED outcome
effect Log {
    tail op log(x: Int) -> Int;
}
handler Same for Log {
    tail log(x: Int) { x }
}
fn ends[l: Log terminates](n: Int) -> Int {
    l.log(n)
}
fn main() -> Int {
    let f = fn[h: Log] |m: Int| -> Int { ends[h](m) };
    with g = Same { f[g](4) }
}
