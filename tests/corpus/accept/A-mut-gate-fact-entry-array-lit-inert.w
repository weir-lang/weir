// corpus.md §5.K.196 A-mut-gate-fact-entry-array-lit-inert ✅ R-EntryFact: `pick([5, 6], i)` under `i == 1`: an array literal of literals runs no code, so the arguments are inert and `i < 2` is read of the local `i` the callee receives
// (kills `src/check/facts.rs:2960:13: delete match arm ExprKind::ArrayLit(es) in Checker<'p>::inert`, as of b3dd1345, under which the literal made the arguments not inert and the call was R-EntryFact) Value 6.
//~ OUTCOME value 6
fn pick(a: Array[2] Int, i: usize) -> Int requires i < 2usize { array_get(&a, i) }
fn main() -> Int {
    let i = 1usize;
    pick([5, 6], i)
}
