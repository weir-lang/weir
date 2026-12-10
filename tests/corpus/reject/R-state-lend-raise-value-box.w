// corpus.md §5.S.2 R-state-lend-raise-value-box ❌ R-HandOut: a `raise` clause's value `&**self.h` becomes the `with`'s, and `finally` replaces the box
// A `raise` clause's value outlives the instance; under decision 7805 it borrows the state, which ends first.
//~ ERROR R-HandOut @6
//~ UNCHECKED violation object-liveness
effect Pk { raise op stop() -> !; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pk { raise stop() { &**self.h } finally { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let p = with c = HP[al](&mut b) { c.stop() }; let v = *p; destroy[al] b; v }
