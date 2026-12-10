// corpus.md §5.A A-cap-1 ✅ the same `alloc` token in the callback and the callee (R-ShareCap; tokens are bitcopy)


//~ OUTCOME value 3
struct V: forget { x: Int }
fn map[a: Alloc, fr: Free](n: Int, f: fn(Int) -> Int) -> Int {
    let b = new[a] V { x: n };
    let r = f(b.x);
    destroy b;
    r
}
fn main[a: Alloc, fr: Free]() -> Int {
    map[a, fr](2, |x: Int| -> Int { let c = new[a] V { x: x }; let y = c.x; destroy c; y +% 1 })
}
//| fn f(xs: &[i32]) -> Vec<Vec<i32>> with Alloc { map(xs, |x| vec![*x; 3]) }
