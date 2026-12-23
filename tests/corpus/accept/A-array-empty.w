// corpus.md §5.W.25 A-array-empty ✅ R-Array: `array_empty<T>()` is the `Array[0] T` of any `T`, a box, a `linear` struct, an atomic and a type parameter of any kind included, and its borrow is a static's (W-Const clause 7, decision 16001)
// `none<T>` returns the empty view of every type it is used at; an owned one of boxes is destroyed, which frees nothing. Value: four lengths of 0, plus 1 when the walk of an empty view runs no step.
// --- shared setup ---
struct Tok: linear { id: Int }
fn none<T: linear>() -> &Slice T { array_view(&array_empty<T>()) }
// --- case ---
//~ OUTCOME value 1
fn main[fr: Free]() -> Int {
    let boxes: Array[0] Box[_] Int = array_empty<Box[_] Int>();
    let bv = array_view(&boxes);
    let seen = bv.len;
    destroy[fr] boxes;
    let steps = 1;
    let v = none<Int>();
    for i in 0usize..v.len { steps = steps +% 1 };
    let t = none<Tok>();
    let a = none<Atomic[Int]>();
    let s = none<Str>();
    wrap<usize, Int>(seen +% t.len +% a.len +% s.len) +% steps
}
