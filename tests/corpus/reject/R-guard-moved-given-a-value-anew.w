// corpus.md §5.K.207 R-guard-moved-given-a-value-anew ❌ W-GuardMoved: the guard's only use of `b` is to give it a value anew, and `b` was destroyed before the abort
// Found by selfhost/fuzz (651369337): the self-hosted check took a guard to name what it reads alone. A copy local it only assigns is no use (W-GuardMoved clause 1).
//~ ERROR W-GuardMoved @9
//~ UNCHECKED violation explicit-drop
struct Ast: forget { n: Int }
fn main[alloc: Alloc, fr: Free, t: Throw]() -> Unit {
    let b = new[alloc] Ast { n: 1 };
    destroy b;
    { t.throw("done") } on_abort { b = new[alloc] Ast { n: 0 }; () }
}
