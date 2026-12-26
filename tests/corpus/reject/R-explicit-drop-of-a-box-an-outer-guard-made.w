// corpus.md §5.K.208 R-explicit-drop-of-a-box-an-outer-guard-made ❌ W-ExplicitDrop: the guard fills `b` and the abort goes on past `c` to `t`, out of `main`: the box is owed on that way, and the second, made after the `with`, at the scope's end
// Found by breaking the self-hosted check: with a mutant of `under` (install.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @9
//~ ERROR W-ExplicitDrop @10
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[al: Alloc, t: Throw]() -> Int {
    let b: Box[heap] P = uninit;
    with c = Catch { if coin() { t.throw("m") on_abort { b = new[al] P { x: 1 }; } } else {} };
    b = new[al] P { x: 2 };
    0
}
