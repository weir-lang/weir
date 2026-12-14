// corpus.md §5.T R-take-apart-drop-glue-wild ❌ W-ExplicitDrop: taking apart a struct that declares `drop` skips only its own glue: a `_` over a field with glue still drops it, which `_` does not (W-ExplicitDrop clause 4)
// `In`'s glue would never run: the struct's skipped glue does not extend to its fields.
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct In: destruct { n: Int } drop { event("in") }
struct Out: destruct { a: In, k: Int } drop { event("out") }
fn main() -> Int {
    match (Out { a: In { n: 5 }, k: 1 }) { Out(_, k) => k }
}
