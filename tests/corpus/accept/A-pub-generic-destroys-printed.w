// corpus.md §5.P.3 A-pub-generic-destroys-printed ✅ A looping generic `pub fn` handed a `Box[_] Cell` for `T`: the interface prints `destroys` (none here), so a body that destroys `x` on a path prints differently (Modularity E4c)
// The review's E4c: `tag`'s body already loops, so a body that destroys `x` on an early path prints the same `may diverge` and differs from this one only in `destroys values of T`, which `main`'s R-TypeBound clause 9 reads (a `Box[_]` needs `Free` that `T`'s undeclared `drops` bound does not supply). The interface prints it (decision 634), so the body-opacity metamorphic test's `destroying` replacement of `tag` prints another interface and is skipped, and without the line it would change `main`'s verdict.
//~ OUTCOME value 5
struct Cell: forget copy {
    v: Int,
}
pub fn tag<T>(x: T, p: Int) -> Option<T> {
    let q = p;
    loop { if q > 0 { q = q -% 1 } else { break } };
    Some<T>(x)
}
fn main[Alloc: Alloc, Free: Free]() -> Int {
    match tag<Box[_] Cell>(new[Alloc] Cell { v: 5 }, 1) {
        Some(b) => {
            let v = b.v;
            destroy b;
            v
        },
        None => 0,
    }
}
