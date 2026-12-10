// corpus.md §5.D.1 R-region-param-result-outlives ❌ R-Escape
// `alloc_in<r: region>[a: Alloc[r]](v: Int) -> Box[r] P` instantiated at an inner block's arena `s` produces `Box[s] P`, which cannot escape `s`'s block (R-Escape; region-liveness monitor).
//~ ERROR R-Escape @8
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn alloc_in<r: region>[a: Alloc[r]](v: Int) -> Box[r] P { new[a] P { x: v } }
fn main[al: Alloc]() -> Int {
    let b = { let s = arena[al](); with s { alloc_in[s.alloc](9) } };
    let v = b.x;
    forget b;
    v
}
