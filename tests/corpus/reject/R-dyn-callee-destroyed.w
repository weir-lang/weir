// corpus.md §5.G R-dyn-callee-destroyed ❌ R-Escape: R-Dyn clause 10, an argument destroys the box it is an argument to, or hands it to a callee that does
//~ ERROR R-Escape @7
//~ UNCHECKED violation object-liveness
fn eat[f: Free](g: Box[_] dyn fn(Int) -> Int) -> Int { destroy g; 1 }
fn main[al: Alloc, f: Free]() -> Int {
    let g = dyn[al] |x: Int| -> Int { x +% 10 };
    g(eat[f](g))
}
