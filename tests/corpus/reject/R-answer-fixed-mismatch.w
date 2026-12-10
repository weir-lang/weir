// corpus.md §5.K.17 R-answer-fixed-mismatch ❌ W-Type

// `handler Zero for Throw { raise throw(m: Str) { 0 } }` fixes the answer type to `Int`; `with t = Zero { if coin() { t.throw("x") } else { true } }` has a `Bool` body: W-Type at the body, with a note at the clause. (kills `answer_check`'s `!has_error` deletions)
//~ ERROR W-Type @6
handler Zero for Throw { raise throw(m: Str) { 0 } }
fn main() -> Bool { with t = Zero { if coin() { t.throw("x") } else { true } } }
