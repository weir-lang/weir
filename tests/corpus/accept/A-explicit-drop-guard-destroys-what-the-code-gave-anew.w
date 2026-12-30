// corpus.md §5.K.17 A-explicit-drop-guard-destroys-what-the-code-gave-anew ✅ the same, with `destroy`
//~ OUTCOME value ()
struct Ast: forget { n: Int }
fn f[al: Alloc, fr: Free, t: Throw]() -> Unit { let b = new[al] Ast { n: 1 }; destroy b; { b = new[al] Ast { n: 2 }; t.throw("x") } on_abort { destroy b }; () }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[al: Alloc, fr: Free]() -> Unit { with t = Catch { f[al, fr, t]() } }
