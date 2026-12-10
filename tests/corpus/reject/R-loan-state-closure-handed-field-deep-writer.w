// corpus.md §5.S.2 R-loan-state-closure-handed-field-deep-writer ❌ W-Type: R-loan-state-closure-handed-callee-writer with the closure naming `self.h` itself and the write two calls down, `w2v` handing it to `w1v`, which hands the payload's `&mut` to `mzs1` (hole 7379)
// W-Type rejects `w1v`'s copy `(*y).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported handing the closure on: the callee's summary wrote region `heap` (hole 7377), so the call in the closure recorded where the handed borrow's `&mut` lands (`Lands::Callee(true)`, `note_landed`), the stand-in the clause's entry loan `&*self` freezes. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
fn w1v(y: &Rc[heap] S2) -> Unit { mzs1((*y).r, 5) }
fn w2v(y: &Rc[heap] S2) -> Unit { w1v(y) }
fn run0(g: fn() -> Unit) -> Unit { g() }
effect Poke { tail op poke() -> Int; }
handler HP(h: &Rc[heap] S2) for Poke { tail poke() { run0(|| -> Unit { w2v(self.h); }); *(*self.h).r } }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = with c0 = HP(&b) { c0.poke() }; destroy b; v }
