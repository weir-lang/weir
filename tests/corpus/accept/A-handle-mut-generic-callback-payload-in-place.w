// corpus.md §5.S.2 A-handle-mut-generic-callback-payload-in-place ✅ value 5: R-handle-mut-generic-callback-writes-payload with the `Int` in the payload, written in place by the callback, `(*y).v = 5`
// A handle's payload is written in place through any copy (decision 82; decision 7713).
//~ OUTCOME value 5
struct S2: forget { v: Int }
fn g<T>(x: &T, f: fn(&T) -> Unit, rd: fn(&T) -> Int) -> Int { f(x); rd(x) }
fn main[al: Alloc]() -> Int { let b = rc[al](S2 { v: 0 }); let v = g<Rc[heap] S2>(&b, |y: &Rc[heap] S2| -> Unit { (*y).v = 5; }, |y: &Rc[heap] S2| -> Int { (*y).v }); destroy b; v }
