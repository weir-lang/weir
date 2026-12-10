// corpus.md §5.K.68 R-region-path-dies-operand-kernel ❌ W-ExplicitDrop, R-Escape: the `!` operand of `x = t.throw(…)` ends the path with `b: Box[o] R` still owed after `o` was destroyed
// The path dies at the operand, before the assignment (decision 693), and there each local still owed that names a region whose binder ended on the path is an R-Escape (`path_dies`, decision 3569).
//~ ERROR W-ExplicitDrop @11
//~ ERROR R-Escape @11
struct R: destruct { f0: Int }
fn main[rt4: Alloc, t: Throw]() -> Int {
    let x = 0;
    let o = arena[rt4]();
    let b = with o { new[o.alloc] R { f0: 3 } };
    destroy o;
    x = t.throw("stop");
    x
}
