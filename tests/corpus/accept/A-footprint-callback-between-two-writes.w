// corpus.md §5.K.208 A-footprint-callback-between-two-writes ✅ `f1` calls a callback inside the value it writes through `x7`, then aborts, and its entry says both (value 0)
// Found by breaking the self-hosted check: without what `callback` (footprint.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ OUTCOME value 0
struct P: forget copy { a: Int, b: Int }
struct R: forget copy {}
struct H: destruct { x: Box[home] P, c: Int }
handler Catch for Throw {
    raise throw(m: Str) { 0}
}
fn f1[al: Alloc, t: Throw](x6: fn(Int) -> Int, x7: &mut H) -> R {
    let x8 = (*x7).c;
    let x9 = replace(&mut *(*x7).x, P {a: x8,b: x6(x8)});
    let x10 = new[al] P {a: x9.b,b: x9.b};
    t.throw("m") on_abort {};}
fn main[al: Alloc]() -> Int {
    let x16 = 2;
        let x18 = with c19 = Catch { 0};
        let x25 = H {x: new[al] P {a: 1,b: x18},c: x16};
        destroy x25; 0}
