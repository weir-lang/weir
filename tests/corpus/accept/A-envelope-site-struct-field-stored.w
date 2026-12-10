// corpus.md §5.K.7 A-envelope-site-struct-field-stored ✅ W-FnValue: R-envelope-site-struct-field's neighbour: the field stores the closure and nothing reads it back (decision 7160)
// Storing a closure literal in a field typed `fn(…) within B` is well-formed; the closure never runs.
//~ OUTCOME value 1
extern "C" fn poke(a: Int) -> Int { a }
limit soft = names only {} ground {heap, block, halt};
struct SF: forget { f: fn() -> Int within soft }
fn main() -> Int {
    let s = SF { f: || -> Int { poke(1) } };
    1
}
