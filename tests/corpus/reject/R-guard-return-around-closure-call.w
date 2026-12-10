// corpus.md §5.K.71 R-guard-return-around-closure-call ❌ R-OnAbort: a guard around a call by name of `h` returns out of `main`, run at the abort inside `h`'s body
// Found tracing the checker panic decision 755 fixes. A guard is checked where it runs, at each abort point inside its guarded expression (decision 718), in its own site's context (`Ctx::enter_lex`); the point here is inside `h`'s body, run at its call (decision 740), which had replaced the context's return type and body scope with the closure's. So `return 3` was judged a return out of the closure: no R-OnAbort, and accepted. Cleanup-escape monitor.
//~ ERROR R-OnAbort @12
//~ UNCHECKED violation cleanup-escape
struct Tok: linear { n: Int }
effect E { fallible op get() -> Int; }
handler F for E { fallible get() { abort(0) } }
fn main() -> Int {
    let r = with e = F {
        let h = || -> Int { e.get() };
        let t = Tok { n: 1 };
        let y = h() on_abort { discard t; return 3 };
        discard t;
        y
    };
    r
}
