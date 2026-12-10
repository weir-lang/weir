// corpus.md §5.J A-alias-within-clause5 ✅ a function within `names only {Log}` passes its callback on to one within `names only {Trace}`, `Trace` a program effect including `Log`
// R-Residual clause 3 asks whether the caller's limit is within the callee's, which `bound::Bound::within` decides by the admission predicate: everything `names only {Log}` admits, `names only {Trace}` admits, `Trace`'s ops being `Log`'s (decision 5430's simplification). Before, aliases were compared by the names they list. Until clause 5 went (decision 5503), the callee's limit was `{}`, which admitted the program effect `Log` by that clause.
//~ OUTCOME value 1
effect Log { tail op log(x: Int) -> Unit; }
effect Trace : Log { }
limit inner_b = names only {Trace} ground {};
limit withlog = names only {Log} ground {};
fn inner(f: fn(Int) -> Int) -> Int within inner_b { f(1) }
fn outer(f: fn(Int) -> Int) -> Int within withlog { inner(f) }
fn main() -> Int { outer(|x: Int| -> Int { x }) }
