// corpus.md §5.K.7 R-envelope-site-match-binder ❌ W-FnValue: a `match` binder of an enum payload typed `fn() -> Int within soft` cannot be called (decision 7160)
// The binder holds a fn value with no summary, so it is never a closure meeting `fn(…) within B`. Unchecked, no binding site types it, so the closure runs unlimited: `effect-row` stays silent (core.md §8.22 *Not observed*).
//~ ERROR W-FnValue @9
//~ UNCHECKED outcome
extern "C" fn poke(a: Int) -> Int { a }
limit soft = names only {} ground {heap, block, halt};
enum EF: forget { F(fn() -> Int within soft) }
fn main() -> Int {
    match F(|| -> Int { poke(1) }) { F(f) => f() }
}
