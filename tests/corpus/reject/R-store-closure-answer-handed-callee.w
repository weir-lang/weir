// corpus.md §5.K.184 R-store-closure-answer-handed-callee ❌ W-ClosureBorrow: as R-store-closure-answer-handed, the store made by a callee of the closure
//~ ERROR W-ClosureBorrow @10
// The borrow is a field of the `Bor` the answer borrows, one position below the answer's type.
//~ UNCHECKED violation borrow-liveness
struct Nest: forget { x: Int, y: Int }
struct Bor: forget { g: &Int }
effect E { linear op go() -> Unit; }
fn ap(f: fn() -> Unit) -> Unit { f() }
fn put(p: &mut &Int, v: &Int) -> Unit { *p = v; }
handler H[al: Alloc](mut r: &mut &Int) for E { linear go() cont k { let v: &Bor = resume k(()); let g = (*v).g; ap(|| -> Unit { put(&mut *self.r, g) }); v } }
fn main[al: Alloc]() -> Int { let z = 1; let p = &z; { let y = 5; let ny = Nest { x: 5, y: 6 }; let b = Bor { g: &y }; let o = with h = H[al](&mut p) { h.go(); &b }; () }; *p }
