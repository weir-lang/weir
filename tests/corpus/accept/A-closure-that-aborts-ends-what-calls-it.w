// corpus.md §5.K.208 A-closure-that-aborts-ends-what-calls-it ✅ W-Type: `f` always aborts, so its call ends the clause: the `Unit` that the clause's text ends in is never answered
// Found by breaking the self-hosted check: with a mutant of `bound` (expr.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 5
effect E { fallible op op() -> Int; }
handler F for E { fallible op() { let f = || -> Int { abort(5) }; let x = f(); } }
fn main() -> Int { with e = F { e.op() } }
