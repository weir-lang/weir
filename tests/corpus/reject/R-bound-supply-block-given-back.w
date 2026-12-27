// corpus.md §5.K.14 R-bound-supply-block-given-back ❌ R-BoundSupply, R-Bound: a clause, and a block, that destroy a box, a count or a boxed closure run the `free` of the capability its block goes back to, which a limit holds as an op performed
// The self-hosted checker noted where the block went and held nothing to it (decision 16613; the matrix rows canon-plain-dyn-nothing-ext and carrier-reclaimer-box-*-drop-ext). The root's `free` does `heap`.
//~ ERROR R-BoundSupply @14
//~ ERROR R-BoundSupply @15
//~ ERROR R-Bound @16
//~ UNCHECKED violation effect-row
limit soft = names only {End, Free} ground {diverge};
effect End<T> { tail op end(x: T) -> Int; }
handler Ends<T: owned>[fr: Free[heap]] for End<Box[heap] T> { tail end(x: Box[heap] T) { destroy x; 1 } }
handler Drops[fr: Free[heap]] for End<Box[heap] dyn fn() -> Unit> { tail end(x: Box[heap] dyn fn() -> Unit) { destroy x; 1 } }
fn ends<T>[e: End<T>](x: T) -> Int within soft { e.end(x) }
fn counts[fr: Free[heap]](x: Rc[heap] Int) -> Int { within soft { destroy x; 1 } }
fn main[al: Alloc, fr: Free]() -> Int {
    let n = with d = Drops[fr] { ends<Box[heap] dyn fn() -> Unit>[d](dyn[al] || -> Unit { () }) };
    let m = with b = Ends<Int>[fr] { ends<Box[heap] Int>[b](new[al] (1)) };
    n +% m +% counts[fr](rc[al](1))
}
