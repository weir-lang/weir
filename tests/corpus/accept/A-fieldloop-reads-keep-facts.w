// corpus.md §5.W.17 A-fieldloop-reads-keep-facts ✅ R-OverflowFact, W-FieldLoop: a field loop that only reads keeps the facts about its fields

// The twin of R-fieldloop-write-any-field whose loop only reads `c.[f]` through `&`: nothing may write `c`, so `c.n < 10` still proves the addition (W-FieldLoop clause 4 applies to writes only). Value 4.
// --- shared setup ---
struct Cnt: forget copy { n: usize, m: usize }
// --- case ---
//~ OUTCOME value 4
fn main() -> usize {
    let c = Cnt { n: 3usize, m: 0usize };
    if c.n < 10usize {
        comptime for f in fields<Cnt>() { let r = &c.[f]; () };
        add_proved(c.n, 1usize)
    } else { 0usize }
}
