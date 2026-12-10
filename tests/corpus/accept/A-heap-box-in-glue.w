// corpus.md §5.D.1 A-heap-box-in-glue ✅ R-DropRow
// A struct holding `Box[heap] P` whose destructor `drop[f: Free[heap]]` logs and lets field glue reclaim the heap box through `f: Free[heap]` (value 4, trace `drop:holder`).
//~ OUTCOME value 4
//~ TRACE drop:holder
struct P: forget { x: Int }
struct Holder: destruct { b: Box[heap] P } drop[f: Free[heap]] { event("drop:holder") }
fn kill[f: Free[heap]](h: Holder) -> Unit { destroy h }
fn main[al: Alloc, fr: Free]() -> Int {
    let h = Holder { b: new[al] P { x: 4 } };
    let v = h.b.x;
    kill[fr](h);
    v
}
