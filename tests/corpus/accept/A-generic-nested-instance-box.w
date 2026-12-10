// corpus.md §5.V A-generic-nested-instance-box ✅ `destroy` of a nested instance of a generic struct frees the `Box` its inner argument owns (value 1)
//~ OUTCOME value 1
struct P: forget { x: Int }
struct H: forget { b: Box[heap] P }
struct W<T: forget>: forget { v: T }
fn main[a: Alloc, f: Free]() -> Int {
    let w = W<W<H>> { v: W<H> { v: H { b: new[a] P { x: 1 } } } };
    let n = w.v.v.b.x;
    destroy w;
    n
}
