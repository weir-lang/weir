// corpus.md §5.K.17 A-closure-own-cap-terminates ✅ a closure's own capability says `terminates`, and what lends nothing is `unpinned` unsaid (decision 17055)
//~ OUTCOME value 8
effect Log {
    tail op log(x: Int) -> Int;
}
handler Same for Log {
    tail log(x: Int) { x }
}
fn ends[l: Log terminates](n: Int) -> Int {
    l.log(n)
}
fn stays[l: Log unpinned](n: Int) -> Int {
    l.log(n)
}
fn main() -> Int {
    let f = fn[h: Log terminates] |m: Int| -> Int { ends[h](m) +% stays[h](m) };
    with g = Same { f[g](4) }
}
