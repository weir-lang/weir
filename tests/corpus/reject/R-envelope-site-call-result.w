// corpus.md §5.K.7 R-envelope-site-call-result ❌ R-Escape, W-FnValue: a function returning `fn() -> Int within soft` cannot be an envelope site (decision 7160)
// Closures are second-class, so a call's result is never a closure meeting `fn(…) within B`, and the `let` binding it has no summary to call. Unchecked, no binding site types the result, so the closure runs unlimited: `effect-row` stays silent (core.md §8.22 *Not observed*).
//~ ERROR R-Escape @9
//~ ERROR W-FnValue @11
//~ ERROR W-FnValue @12
//~ UNCHECKED outcome
extern "C" fn poke(a: Int) -> Int { a }
limit soft = names only {} ground {heap, block, halt};
fn mk() -> fn() -> Int within soft { || -> Int { poke(1) } }
fn main() -> Int {
    let f = mk();
    f()
}
