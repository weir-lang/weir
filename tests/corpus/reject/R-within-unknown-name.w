// corpus.md §5.D.1 R-within-unknown-name ❌ W-Name (clause 8): a `within` block's limit names `limit` items and declared effects, as a function's and a callback type's do, wherever the block is
// Accepted, such a block bounded nothing: a misspelt limit was a limit silently absent.
//~ ERROR W-Name @10
//~ ERROR W-Name @11
//~ ERROR W-Name @15
//~ ERROR W-Name @16
effect E { tail op o() -> Int; }
handler H for E {
    // `quite` for `quiet`; no effect `Alocc`; the same inside a closure and in a `finally`.
    tail o() { within quite { 1 } }
    finally { within quiet + quite { () } }
}
limit quiet = names only {} ground {};
fn main[al: Alloc]() -> Int {
    within names except {Alocc} { let b = new[al] (7); destroy b };
    let f = || -> Int { within names only {Alocc} { 2 } };
    with h = H { h.o() } +% f()
}
