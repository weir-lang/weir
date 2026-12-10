// corpus.md §5.K.34 A-footprint-deep-path ✅ R-Footprint: a struct at path depth 8 is still expanded into its fields when looking for shapes
// Shape paths are cut at more than 8 steps; `w.d.d.d.d.d.d.d.d` (8 steps) is a struct of one `Int` field, so it holds no shape and `set`'s write below it keeps `p`, a payload borrow through `w.o`. Value 4. (kills `src/check/footprint.rs:98:66: replace > with >= in Checker<'_>::shape_paths` and `… replace > with == …`) R-footprint-deep-path borrows `e` directly instead (decision 7186).
//~ OUTCOME value 4
enum Opt: forget copy { Full(Int), Empty }
struct D8: forget copy { x: Int }
struct D7: forget copy { d: D8 }
struct D6: forget copy { d: D7 }
struct D5: forget copy { d: D6 }
struct D4: forget copy { d: D5 }
struct D3: forget copy { d: D4 }
struct D2: forget copy { d: D3 }
struct D1: forget copy { d: D2 }
struct W: forget copy { o: &mut Opt, d: D1 }
fn set(w: &mut W) -> Unit { w.d.d.d.d.d.d.d.d.x = 1 }
fn main() -> Int {
    let e = Full(4);
    let w = W { o: &mut e, d: D1 { d: D2 { d: D3 { d: D4 { d: D5 { d: D6 { d: D7 { d: D8 { x: 0 } } } } } } } } };
    match &*w.o { Full(p) => { set(&mut w); *p }, Empty => 0 }
}
