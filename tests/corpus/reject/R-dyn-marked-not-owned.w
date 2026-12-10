// corpus.md §5.W.18 R-dyn-marked-not-owned ❌ R-TypeBound: a box marked `&` may hold a borrow, so it is not `owned` (decision 9955)
// A-dyn-owned-satisfies-owned with the box marked and capturing a borrow. No monitor fires: `k` outlives the box.
//~ ERROR R-TypeBound @10
struct Keep<T: owned>: destruct { v: T }
fn keep<T: owned>(x: T) -> Keep<T> { Keep<T> { v: x } }
fn main[al: Alloc]() -> Int {
    let k = 2;
    let p = &k;
    let f = dyn[al] & |y: Int| -> Int { y *% *p };
    let s = keep<Box[heap] dyn & fn(Int) -> Int>(f);
    let g = &s.v;
    let v = g(21);
    destroy s;
    v
}
