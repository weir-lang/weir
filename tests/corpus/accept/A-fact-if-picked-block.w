// corpus.md §5.W.1 A-fact-if-picked-block ✅ R-OverflowFact: `let w = { if n == 0 { 1 } else { n } }`, the conditional as a transparent block's tail, binds `w` on each branch's path as the bare conditional does, so `div_proved(100, w)` is accepted (decision 9991)
// Clause 19 through clause 3's transparent block (`picked` reads the block's tail; the mutant deleting that arm refused it, decision 9998). Value 25.
//~ OUTCOME value 25
fn q(n: Int) -> Int {
    let w = { if n == 0 { 1 } else { n } };
    div_proved(100, w)
}
fn main() -> Int { q(4) }
