// corpus.md §5.K.207 A-guard-ends-what-the-code-gave-anew ✅ W-GuardMoved: `b` was destroyed, and the code around the guard gives it a value anew before it aborts, which the guard destroys
// `n` is a `u32` so that the case lies outside Kernel W: `KW.check` always reports a guard's own check (docs/decisions.md "Transcription choices", decision 732), here W-Move at the guard's `b`.
//~ OUTCOME value ()
struct Ast: forget { n: u32 }
handler Catch for Throw { raise throw(m: Str) { () } }
fn f[al: Alloc, fr: Free, t: Throw]() -> Unit {
    let b = new[al] Ast { n: 1 };
    destroy b;
    { b = new[al] Ast { n: 3 }; t.throw("x") } on_abort { destroy b };
    destroy b
}
fn main[al: Alloc, fr: Free]() -> Unit { with t = Catch { f[al, fr, t]() } }
