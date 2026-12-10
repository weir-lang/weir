// corpus.md §5.W.25 A-array-field-box ✅ R-Array: an array is a struct field by value, laid out as `n * size(T)` at `align(T)`, and its elements are reached through the field, also behind a `Box` (decision 4350)
// `w.xs[1]` is 2; the boxed struct's element 2 is set to 31 through `array_mut[p]`; `w.tag` 4 and the box's `tag` 5. Value 42.
//~ OUTCOME value 42
struct W: forget { xs: Array[3] Int, tag: Int }
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let w = W { xs: [1, 2, 3], tag: 4 };
    let s = array_get(&w.xs, 1usize);
    let b = new[a] W { xs: [10, 20, 30], tag: 5 };
    let m = array_mut[p](&mut b.xs, 2usize);
    *m = 31;
    let t = array_get[p](&b.xs, 2usize);
    let g = b.tag;
    destroy[f] b;
    s +% t +% w.tag +% g
}
