// corpus.md §5.K.17 R-explicit-drop-guard-before-the-code-gave-anew ❌ W-Move, R-Bound: A-explicit-drop-guard-destroys-what-the-code-gave-anew with an abort before the assignment too: there the guard finds the value the function destroyed
//~ ERROR W-Move @6
//~ ERROR R-Bound @8
//~ UNCHECKED violation object-liveness
struct Ast: forget { n: Int }
fn f[al: Alloc, fr: Free, t: Throw]() -> Unit { let b = new[al] Ast { n: 1 }; destroy b; { t.throw("y"); b = new[al] Ast { n: 2 }; t.throw("x") } on_abort { destroy b }; () }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[al: Alloc, fr: Free]() -> Unit { with t = Catch { f[al, fr, t]() } }
