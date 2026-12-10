// corpus.md §5.W.18 A-dyn-owned-satisfies-owned ✅ R-TypeBound: an unmarked `dyn` box holds no borrow, so it is `owned` and instantiates `T: owned` (decision 9955)
// Rust: `Box<dyn Fn(i64) -> i64>` is `'static`.
//~ OUTCOME value 42
struct Keep<T: owned>: destruct { v: T }
fn keep<T: owned>(x: T) -> Keep<T> { Keep<T> { v: x } }
fn main[al: Alloc]() -> Int {
    let k = 2;
    let f = dyn[al] |y: Int| -> Int { y *% k };
    let s = keep<Box[heap] dyn fn(Int) -> Int>(f);
    let g = &s.v;
    let v = g(21);
    destroy s;
    v
}
