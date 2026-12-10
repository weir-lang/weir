// corpus.md §5.W.18 A-dyn-supplied-root-alloc ✅ R-Dyn: a boxed closure allocates through the root `Alloc` each call supplies
// The body runs `Alloc`, its type's row (R-Dyn clause 2); the root `Alloc`'s clause row `{heap, block, …}` is the supplied capability's, which the call takes (clause 8), not the body's: the `effect-row` monitor holds a box's own code only (decision 7112). Value 1.
//~ OUTCOME value 1
struct P: forget { x: Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let f = dyn[al] fn[c: Alloc] |x: Int| -> Int { let p = new[c] P { x: x }; let v = p.x; forget p; v };
    let v = f[al](1);
    destroy f;
    v
}
