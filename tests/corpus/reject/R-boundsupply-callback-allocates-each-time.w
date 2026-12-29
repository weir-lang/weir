// corpus.md §5.K.208 R-boundsupply-callback-allocates-each-time ❌ R-BoundSupply: `g` allocates in an arena backed by `al` inside a limit that names it not, at each of its two calls
// Found by breaking the self-hosted check: without what `Asked::starts` (extent.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-BoundSupply @13
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) {} }
limit soft = names only {Alloc,} ground {} ;
fn rh(y: &mut Arena) -> Unit { let q = alloc_ref(*y, 0);}
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let g: fn(&mut Arena[a]) -> Unit within soft = |x: &mut Arena[a]| -> Unit { rh(x) };
        g(&mut a);
        g(&mut a); 0}
}
