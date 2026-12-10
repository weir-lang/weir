// corpus.md §5.M.4 R-old-bound-item ❌ PARSE (grammar) A limit is declared `limit L = …;`: the old keyword `bound` is refused, with the machine-applicable fix that writes `limit`

// `bound` names only a constraint on a parameter (a capability's or a type's); a behaviour bound is a limit.
//~ PARSE @5
bound nodiv = ground { halt };
fn main() -> Int within nodiv { 0 }
