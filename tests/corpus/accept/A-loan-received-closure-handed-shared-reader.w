// corpus.md §5.S.2 A-loan-received-closure-handed-shared-reader ✅ value 0: a closure handed to `run0` hands `x: &Rc[heap] S2` on to `rdx`, which only reads through the `&mut` the payload holds; `f` reads through `x` after (decision 7340)
// A shared borrow handed on writes only what its callee's summary says (`Lands::Callee`, decision 7330): `rdx` writes nothing, so the closure records no write of the storage the entry loan `&*x` freezes, and handing it on ends nothing. Recorded as if the call wrote what the `&mut` points to (`Lands::Place`), the closure would end `&*x` where it is handed on, refusing the read after. R-loan-received-closure-handed-shared-writer is the neighbour whose callee writes.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
fn rdx(h: &Rc[heap] S2) -> Int { *(**h).r }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f(x: &Rc[heap] S2) -> Int { run0(|| -> Unit { let t = rdx(x); }); *(**x).r }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = f(&b); destroy b; v }
