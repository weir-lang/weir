// corpus.md §5.K.207 R-explicit-drop-guard-sets-over-what-the-code-gave ❌ W-ExplicitDrop: `b` was destroyed, the guarded code gives it a value anew and aborts, and the guard sets it over that
// Found by selfhost/fuzz (7296021): the self-hosted check judged the guard on the storage there before the code alone.
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct Ast: forget { n: Int }
fn f[al: Alloc, fr: Free, t: Throw]() -> Unit {
    let b = new[al] Ast { n: 1 }; destroy b;
    { b = new[al] Ast { n: 2 }; t.throw("x") } on_abort { b = new[al] Ast { n: 3 }; destroy b }; destroy b
}
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[al: Alloc, fr: Free]() -> Unit { with t = Catch { f[al, fr, t]() } }
