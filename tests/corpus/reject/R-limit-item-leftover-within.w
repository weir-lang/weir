// corpus.md §5.M.4 R-limit-item-leftover-within ❌ PARSE (grammar) A `within` after a result type ending in a `fn` type is that type's; one left over once the type has its limit is refused, with the fix that parenthesises the result type to give the function the limit

// The printers write a function's limit after such a result type only in parentheses: `-> (fn() -> Int within nodiv) within realtime`.
//~ PARSE @6
limit nodiv = ground { halt };
fn mk() -> fn() -> Int within nodiv within realtime { || -> Int { 1 } }
fn main() -> Int { 0 }
