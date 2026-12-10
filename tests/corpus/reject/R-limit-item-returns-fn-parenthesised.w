// corpus.md §5.K.4 R-limit-item-returns-fn-parenthesised ❌ R-Escape, R-Residual A function's limit after a parenthesised result type ending in a `fn` type is the function's: its looping body is outside `nodiv`

// R-limit-fn-type-takes-within writes the same `within` without the parentheses, where it is the result type's.
//~ ERROR R-Escape @7
//~ ERROR R-Residual @8
limit nodiv = ground { halt };
fn mk() -> (fn() -> Int) within nodiv {
    loop { }
}
fn main() -> Int { 0 }
