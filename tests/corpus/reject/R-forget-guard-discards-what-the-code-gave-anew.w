// corpus.md §5.K.17 R-forget-guard-discards-what-the-code-gave-anew ❌ R-Forget: the guard of an `on_abort` discards a value that was gone where the code around it starts, which gives one of a type that `discard` does not take (R-Forget)
//~ ERROR R-Forget @5
//~ UNCHECKED violation explicit-drop
struct Ast: forget { n: Int }
fn f[al: Alloc, fr: Free, t: Throw]() -> Unit { let b = new[al] Ast { n: 1 }; destroy b; { b = new[al] Ast { n: 2 }; t.throw("x") } on_abort { discard b }; () }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[al: Alloc, fr: Free]() -> Unit { with t = Catch { f[al, fr, t]() } }
