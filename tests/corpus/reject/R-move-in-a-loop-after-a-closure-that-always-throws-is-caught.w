// corpus.md §5.K.208 R-move-in-a-loop-after-a-closure-that-always-throws-is-caught ❌ W-Move: the `with` ends whether or not the closure throws, so the loop after it is reached, and destroys `b` twice
// Found by breaking the self-hosted check: with a mutant of `throws` (call.weir) it told otherwise, and no other case showed it.
//~ ERROR W-Move @13
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) {} }
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let v = with c = Catch {
        let f = || -> Unit { c.throw("x") };
        f();
    };
    for zz in 0..2 { destroy b; };
    0
}
