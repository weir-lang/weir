// corpus.md §5.K.208 A-terminal-clause-with-a-loop-that-breaks-at-once ✅ R-Conform: `loop { break; }` ends, so the `terminal` clause comes to its `fatal`: a loop whose body always leaves it does not diverge
// Found by breaking the self-hosted check: with a mutant of `leaves` (parts.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value ()
effect K { terminal op die() -> !; }
handler Die[f: Fatal, al: Alloc, fr: Free] for K {
    terminal die() {
        let g = dyn[al] || -> Unit {};
        destroy g;
        loop { break; };
        f.fatal("x")
    }
}
fn main[f: Fatal, al: Alloc, fr: Free]() -> Unit { with k = Die[f, al, fr] {} }
