// corpus.md §5.K.62 R-fallible-abort-queue-fixes-answer ❌ W-Type: a `fallible` clause's `abort(queue())` fixes its handler's answer type to a queue, and the body's `Int` is not one
// The answer type is the first clause value that reaches the `with` (`clause_with_ty`): a `fallible` clause's first `abort` value whose type is concrete. A fresh queue is concrete there, though it fixes no answer where `R` meets it as a hint (`answer_meets`). Found by the mutation pass over decision 724 (`check_clause`'s `abort_ty`, `find`'s `!`). No monitor: a type error.
//~ ERROR W-Type @7
effect Fx { fallible op fx(x: Int) -> Int; }
handler Q for Fx { fallible fx(x: Int) { abort(queue()) } }
fn main() -> Int {
    with q = Q { let n = q.fx(1); n }
}
