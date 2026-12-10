// corpus.md §5.K.7 R-envelope-site-struct-field ❌ W-FnValue: a closure read out of a struct field typed `fn() -> Int within soft` cannot be passed for a callback (decision 7160)
// A field may store a closure literal, but the value read back has no summary, so it can be neither called nor passed. Unchecked, `ge`'s parameter binds it with its envelope and `effect-row` fires at the extern call.
//~ ERROR W-FnValue @11
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
limit soft = names only {} ground {heap, block, halt};
struct SF: forget { f: fn() -> Int within soft }
fn ge(f: fn() -> Int within soft) -> Int { f() }
fn main() -> Int {
    let s = SF { f: || -> Int { poke(1) } };
    ge(s.f)
}
