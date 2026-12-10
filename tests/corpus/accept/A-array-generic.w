// corpus.md §5.W.25 A-array-generic ✅ R-TypeBound: a generic function over `&Array[4] T` is instantiated at two element types, and one over `&Slice[_] T` takes views of arrays of any length (decision 4353)
// `first` copies element 0 (`T: copy`); `count` borrows every element; `total` sums a view of four and a view of two elements. Value `10 + 1 - 1 + 4 + 100 + 30` → 144.
//~ OUTCOME value 144
use std::slice::{get as slice_get};
struct P: forget copy { x: Int }
fn first<T: copy>(a: &Array[4] T) -> T { array_get(a, 0usize) }
fn count<T>(a: &Array[4] T) -> Int {
    let n = 0;
    for i in 0usize..4usize { let r = array_ref(a, i); n = n +% 1 };
    n
}
fn total(s: &Slice[_] Int) -> Int {
    let t = 0;
    for i in 0usize..s.len { if i < s.len { t = t +% slice_get<Int>(s, i) } else { () } };
    t
}
fn main() -> Int {
    let xs = [10, 20, 30, 40];
    let ps = [P { x: 1 }, P { x: 2 }, P { x: 3 }, P { x: 4 }];
    let two = [10, 20];
    first<Int>(&xs) +% first<P>(&ps).x -% 1 +% count<P>(&ps) +% total(array_view(&xs)) +% total(array_view(&two))
}
