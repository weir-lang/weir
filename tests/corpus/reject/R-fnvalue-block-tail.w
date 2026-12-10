// corpus.md §5.L.1 R-fnvalue-block-tail ❌ W-FnValue

// `let d = { c; g }` ends in callback `g`; the summary of closure `c`, an earlier statement, must not stand for it. Calling `d` takes `g`'s abort while linear `l` is live (linear monitor).
//~ ERROR W-FnValue @10
//~ ERROR W-FnValue @12
//~ UNCHECKED violation linear
struct L: linear { x: Int }
fn run(g: fn() -> Unit) -> Unit {
    let c = || -> Unit { () };
    let d = { c; g };
    let l = L { x: 1 };
    d();
    discard l;
}
fn main[t: Throw]() -> Unit {
    run(|| -> Unit { t.throw("boom") })
}
//| fn run(g: fn() -> Unit) -> Unit {
//|     let c = || -> Unit { () };
//|     let d = { c; g };
//|     let l = L { x: 1 };
//|     d();
//|     discard l;
//| }
