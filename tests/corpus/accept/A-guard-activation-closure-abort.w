// corpus.md §5.K.71 A-guard-activation-closure-abort ✅ R-OnAbort: a closure made before `with ar` aborts inside the activation, crossing a guard there: the guard runs in its own site's context, `ar` active (`value 7`, trace `guard`)

// Found by the generator in the round's 100,000-program sweep (seeds 29407, 42648, 105142: a checker panic, `enter_lex` cutting `Ctx::active` to the guard's length; present at 4bf90fa3; [INFERENCE] since decision 740, whose closure runs replace the active regions). A body run at its call replaces the active regions with its literal's, so the guard's site is not under a prefix of them: the mark holds them by value (decision 755).
//~ OUTCOME value 7
//~ TRACE guard
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { 7 } }
fn main[al: Alloc]() -> Int {
    with t = Catch {
        let f = || -> Int { t.throw("e") };
        let ar = arena[al]();
        with ar {
            let v = P { x: f() } on_abort { event("guard") };
            v.x
        }
    }
}
