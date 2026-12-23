// corpus.md §5.W.16 R-const-borrow-not-frozen ❌ W-Type: a constant of a type that is not frozen has no static: a struct with drop glue, whose glue would never run, a `linear` one, never consumed, and a variant of a type that may own (W-Const clause 7, decision 16000)
// Bound to a local each is destroyed or owed at its scope's end. A run without the checker refuses each too.
// --- shared setup ---
struct Guard: destruct { fd: Int } drop { event("closed") }
struct Tok: linear { id: Int }
// --- case ---
//~ ERROR W-Type @12
//~ ERROR W-Type @13
//~ ERROR W-Type @14
//~ ERROR W-Type @15
//~ UNCHECKED ill-formed
fn guard() -> &Guard { &Guard { fd: 3 } }
fn tok() -> &Tok { &Tok { id: 1 } }
fn boxed<r: region>(b: &Box[r] Int) -> &Option<Box[r] Int> { &None<Box[r] Int> }
fn param<T: linear>(x: &T) -> &Option<T> { &None<T> }
fn main() -> Int {
    let g = guard();
    let t = tok();
    (*g).fd +% (*t).id
}
