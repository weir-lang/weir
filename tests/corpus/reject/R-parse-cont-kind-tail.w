// corpus.md §5.M.4 R-parse-cont-kind-tail ❌ PARSE (W-Cont)

// A `Cont` type names a suspending kind (`linear` or `once`): a `tail` op has no continuation.
//~ PARSE @5
fn f(k: Cont[Int, tail]) -> Unit { () }
fn main() -> Unit { () }
