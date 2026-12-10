// corpus.md §5.W.4 A-drops-undeclared-not-destroyed ✅ R-TypeBound: a function that never destroys its `T` admits any `T`
// `id` moves `x` out: its summary destroys no type parameter, so its undeclared bound is not checked.
//~ OUTCOME value 4
struct P: forget { x: Int }
fn id<T>(x: T) -> T { x }
fn main[a: Alloc, f: Free]() -> Int {
    let b = id<Box[_] P>(new[a] P { x: 4 });
    let r = b.x;
    destroy b;
    r
}
