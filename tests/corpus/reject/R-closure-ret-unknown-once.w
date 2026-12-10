// corpus.md §5.K.33 R-closure-ret-unknown-once ❌ W-Name: a closure's unknown return type is reported once, not again as a W-Type against the `let`'s `fn` type
// (kills `src/check/mod.rs:366:53: replace || with && in has_error`) the ill-formed return type makes the closure's type `fn(Int) -> {error}`, which mentions an error through its return alone and so matches `fn(Int) -> Int` (decision 98).
//~ ERROR W-Name @4
fn main() -> Int { let g: fn(Int) -> Int = |x: Int| -> Nope { x }; 0 }
