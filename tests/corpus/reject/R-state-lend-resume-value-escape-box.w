// corpus.md §5.S.2 R-state-lend-resume-value-escape-box ❌ R-HandOut, R-Escape: a `linear` clause resumes with `&**self.h`; the value leaves the `with` and `finally` replaces the box
// The `resume` value borrows the instance's state (decision 7805) and so does the `with`'s value, past the instance's end.
//~ ERROR R-HandOut @7
//~ ERROR R-Escape @8
//~ UNCHECKED violation object-liveness
effect Pk { linear op peek() -> &Int; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pk { linear peek() cont k { resume k(&**self.h) } finally { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let p = with c = HP[al](&mut b) { c.peek() }; let v = *p; destroy[al] b; v }
