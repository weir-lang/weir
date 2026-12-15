// corpus.md §5.S.2 R-state-lend-outside-mut-replace-box ❌ R-HandOut, R-Loan: R-state-lend-outside-mut-write-under-result with a `Box`: `replace(r, …)` frees what `p` reads
// Found by the StateKernel hunt (c47). The result refines the loan the state holds, which the call writing through `r` ends.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation object-liveness
effect Pk2 { tail op peek() -> &Int; tail op poke() -> Unit; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pk2 { tail peek() { &**self.h } tail poke() { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let r = &mut b; let v = with a = HP[al](r) { let p = a.peek(); let o = replace(r, new[al] (7)); destroy[al] o; *p }; destroy[al] b; v }
