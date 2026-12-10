// corpus.md §5.S.2 R-state-lend-clause-across-resume-field-box ❌ R-Loan: a `linear` clause holds `s = &**self.m.r`, through a state struct's `&mut` field, across `resume k(())`, during which the body's `c.poke()` replaces the box
// The reborrow reaches its storage from field `m` through a field and an `&mut`, so it borrows the clause's own state (decision 7805), which `resume` lends to the body's uses of the instance (R-Loan clause 5).
//~ ERROR R-Loan @7
//~ UNCHECKED violation receiver-loan
struct P: forget { r: &mut Box[heap] Int }
effect Y { linear op wait() -> Unit; tail op poke() -> Unit; }
handler HY[al: Alloc[heap]](mut m: P) for Y { linear wait() cont k { let s = &**self.m.r; let r = resume k(()); *s +% r } tail poke() { let o = replace(self.m.r, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = with c = HY[al](P { r: &mut b }) { c.wait(); c.poke(); 0 }; destroy[al] b; v }
