// corpus.md §5.D.1 A-closure-outer-region-param ✅ R-Home
// A closure parameter typed `Ref[a] P` names the owner `a`, which the call does not instantiate: it stays `a`, while only an unfixed `_` becomes the caller's ambient region (decision 265 moved this mapping).
//~ OUTCOME value 7
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    let f = |y: Ref[a] P| -> Int { y.x };
    f(p)
}
