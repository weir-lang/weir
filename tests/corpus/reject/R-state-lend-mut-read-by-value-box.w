// corpus.md §5.S.2 R-state-lend-mut-read-by-value-box ❌ R-HandOut: a clause reads the state's `&mut` by value, `let r = self.h; &**r`, under an op declared `-> &{} Int`
// Found by the StateKernel hunt (c05; base and master accept it). An `&mut` read out of `self` is a reborrow through the path it was reached by, a borrow of the state as `&mut *self.h` is (decision 7805), so `&**r` borrows the state, which `&{}` does not admit.
//~ ERROR R-HandOut @6
//~ UNCHECKED violation object-liveness
effect Pd { tail op peek() -> &{} Int; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pd { tail peek() { let r = self.h; &**r } finally { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let p = with c = HP[al](&mut b) { c.peek() }; let v = *p; destroy[al] b; v }
