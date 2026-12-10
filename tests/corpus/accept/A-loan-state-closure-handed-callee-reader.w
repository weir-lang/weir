// corpus.md §5.S.2 A-loan-state-closure-handed-callee-reader ✅ value 0: R-loan-state-closure-handed-callee-writer with `r1`, which only reads through the payload's `&mut`; the clause reads through `self.h` after (hole 7379)
// `r1`'s summary writes no region storage, so the call in the closure records no landing (`Lands::Callee(false)`, decision 7340's precision): handing the closure on ends nothing and the read after is the clause's. The same call in the clause itself, `r1(self.h)`, is R-Loan by the handing rule, which judges the argument by its type.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
fn r1(y: &Rc[heap] S2) -> Unit { let t = *(*y).r; }
fn run0(g: fn() -> Unit) -> Unit { g() }
effect Poke { tail op poke() -> Int; }
handler HP(h: &Rc[heap] S2) for Poke { tail poke() { let hh = self.h; run0(|| -> Unit { r1(hh); }); *(*self.h).r } }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = with c0 = HP(&b) { c0.poke() }; destroy b; v }
