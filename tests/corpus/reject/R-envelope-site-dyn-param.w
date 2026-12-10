// corpus.md §5.K.7 R-envelope-site-dyn-param ❌ W-FnValue: a `dyn` box's closure parameter typed `fn() -> Int within soft` cannot be an envelope site (decision 7160)
// A boxed closure takes no callbacks either (R-Envelope clause 12). Unchecked, the interpreter binds the parameter with its envelope and `effect-row` fires at the extern call.
//~ ERROR W-FnValue @8
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
limit soft = names only {} ground {heap, block, halt};
fn main[al: Alloc]() -> Int {
    let g = dyn[al] |f: fn() -> Int within soft| -> Int { f() };
    let n = g(|| -> Int { poke(1) });
    destroy g;
    n
}
