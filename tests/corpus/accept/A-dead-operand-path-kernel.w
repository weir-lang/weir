// corpus.md §5.K.68 A-dead-operand-path-kernel ✅ R-Escape: `x = t.throw(…)` ends the path at its `!` operand, before the write: the linear `L` made after it is dead code
// Decision 693 in `KW.check`: a path dies at any expression of type `!` (`chkExpr`), not only at a `let`, a `;` or a block. Before decision 746 the model went on past the throw and reported R-Linear at `l`, which weir never reaches. Found by the Kernel W generator (`WEIR_GEN_FRAGMENT`).
//~ OUTCOME unwind "stop"
struct L: linear {}
fn main[t: Throw]() -> Int {
    let x = 0;
    x = t.throw("stop");
    let l = L {};
    x
}
