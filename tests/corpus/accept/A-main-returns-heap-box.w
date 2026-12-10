// corpus.md §5.D.1 A-main-returns-heap-box ✅ W-ExplicitDrop
// `main` returns a `Box[heap] P` an `Alloc[heap]` handler's op made: the value `main` returns is handed to the root, which owns the box, as it owns a `linear` or `destruct` value `main` returns, so the explicit-drop monitor's end-of-run heap sweep does not count it (decision 335; found by the mutation fuzzer, `WEIR_MUT_SEED=13337`, `var-rename > ty-replace@ret > var-rename` on A-effect-op-heap-region, where the sweep fired on it). A heap box nothing owns at the end of the run is still explicit-drop (R-heap-nested-box-dropped).
//~ OUTCOME value P { .. }
struct P: forget { x: Int }
effect Mk { tail op mk() -> Box[heap] P; }
handler H[al: Alloc[heap]] for Mk { tail mk() { new[al] P { x: 3 } } }
fn main[al: Alloc]() -> Box[heap] P {
    let b = with m = H[al] { m.mk() };
    let v = b.x;
    forget v;
    b
}
