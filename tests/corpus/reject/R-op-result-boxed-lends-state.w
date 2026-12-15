// corpus.md §5.K.48 R-op-result-boxed-lends-state ❌ R-HandOut, R-Loan: an op returning a box of a struct whose field is `&A` may lend a handler state holding an `A`; the clause does, and a perform that writes the state while the result is held is R-Loan
// (kills `src/check/handlers.rs:2297:13: delete match arm Ty::Boxed(_, t) | Ty::RRef(_, t) | Ty::Ptr(_, t) | Ty::Slice(_, t) | Ty::Gen(_, t) | Ty::Rc(_, t) | Ty::Mutex(t) | Ty::Atomic(t) | Ty::Cont(t, _) | Ty::Queue(t, _) in Checker<'p>::borrow_targets`) `borrow_targets` walks into a box: the `W` inside holds an `&A`, which may point at the state's `A`.
//~ ERROR R-HandOut @9
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
struct A: forget copy { x: Int }
struct W: forget { p: &A }
effect E { tail op get() -> Box[heap] W; tail op bump() -> Unit; }
handler H[al: Alloc[heap]](mut a: A) for E { tail get() { new[al] W { p: &self.a } } tail bump() { self.a.x = self.a.x +% 1; } }
fn main[al: Alloc, fr: Free]() -> Int {
    with h = H[al](A { x: 3 }) { let w = h.get(); h.bump(); let v = (*w).p.x; destroy w; v }
}
