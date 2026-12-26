// corpus.md §5.K.208 R-explicit-drop-past-a-field-loop-that-aborts ❌ W-ExplicitDrop: every turn of the `comptime for` throws, and `P` has no field, so there is no turn: `r` is owed its `destroy` past the `with`
// Found by breaking the self-hosted check: with a mutant of `differs` (flow.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation explicit-drop
struct P: forget copy {}
struct R: destruct { tag: Str } drop {}
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    let r = R { tag: "r" };
    let n = with t = Catch { comptime for g in fields<P>() { t.throw("x") }; 0 };
    n
}
