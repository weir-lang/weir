// corpus.md §5.M.4 R-old-fn-type-env ❌ PARSE (grammar) A `fn` type's limit is written `within B`: the old form `env B` is refused, with the machine-applicable fix that writes `within`

// The `fn` type's slot keeps its place after the result; only its keyword changed.
//~ PARSE @6
limit nodiv = ground { halt };
fn run(f: fn() -> Int env nodiv) -> Int { f() }
fn main() -> Int { run(|| -> Int { 1 }) }
