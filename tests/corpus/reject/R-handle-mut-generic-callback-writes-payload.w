// corpus.md §5.S.2 R-handle-mut-generic-callback-writes-payload ❌ W-Type: generic `g<T>(x: &T, f, rd)` hands `x` to a callback that, at `T = Rc[heap] S2`, writes through the `&mut` the payload holds; `rd(x)` reads it after (WriteHunt finding 1)
// The write is in the concrete callback, past the handle: W-Type there (decision 82, K1; decision 7713), where R-Loan could not see the generic `x`'s loan ended. Unchecked, frozen-referent reports the read. Neighbour: A-handle-mut-generic-callback-payload-in-place.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn g<T>(x: &T, f: fn(&T) -> Unit, rd: fn(&T) -> Int) -> Int { f(x); rd(x) }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = g<Rc[heap] S2>(&b, |y: &Rc[heap] S2| -> Unit { *(*y).r = 5; }, |y: &Rc[heap] S2| -> Int { *(*y).r }); destroy b; v }
