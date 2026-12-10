// corpus.md §5.K.4 R-limit-fn-type-takes-within ❌ R-Escape A `within` after a result type ending in a `fn` type is that type's limit, not the function's: the looping body is not judged against `nodiv`

// R-limit-item-returns-fn-parenthesised gives the same limit to the function, whose body R-Residual then judges.
//~ ERROR R-Escape @6
limit nodiv = ground { halt };
fn mk() -> fn() -> Int within nodiv {
    loop { }
}
fn main() -> Int { 0 }
