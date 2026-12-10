// corpus.md §5.S.2 R-state-lend-raise-mut-read-by-value-box ❌ R-HandOut: a `raise` clause's value `&**r` with `r = self.h`; `finally` replaces the box
// Found by the StateKernel hunt (c15; base and master accept it): the by-value read borrows the state (decision 7805), which the `with`'s value outlives.
//~ ERROR R-HandOut @6
//~ UNCHECKED violation object-liveness
effect Pk { raise op stop() -> !; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pk { raise stop() { let r = self.h; &**r } finally { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let p = with c = HP[al](&mut b) { c.stop() }; let v = *p; destroy[al] b; v }
