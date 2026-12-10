// corpus.md §5.S.2 R-state-lend-out-param-mut-read-by-value-box ❌ R-Store: a clause stores `&**r`, `r = self.h`, through a `keep` out parameter `out: &mut &Int`
// Found by the StateKernel hunt (c24; base and master accept it): the stored borrow is of the state (decision 7805), which the caller's storage outlives.
//~ ERROR R-Store @6
//~ UNCHECKED violation object-liveness
effect Pk { tail op stash(out: &mut &Int) -> Unit; tail op poke() -> Unit; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pk { tail stash(out: &mut &Int) { let r = self.h; *out = &**r } tail poke() { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let z = 0; let q = &z; let v = with c = HP[al](&mut b) { c.stash(&mut q); c.poke(); *q }; destroy[al] b; v }
