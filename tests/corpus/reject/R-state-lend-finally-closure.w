// corpus.md §5.S.2 R-state-lend-finally-closure ❌ R-HandOut, R-Escape: the result leaves the `with`, and `finally` writes `*self.h` through a closure it calls
// As R-state-lend-finally-writes-under-result: the `with`'s value borrows the state (decision 7805), whoever writes in `finally`.
//~ ERROR R-HandOut @7
//~ ERROR R-Escape @8
//~ UNCHECKED violation frozen-referent
effect Pk { tail op peek() -> &Int; }
handler HP(mut h: &mut Int) for Pk { tail peek() { &*self.h } finally { let g = || -> Unit { *self.h = 5 }; g() } }
fn main() -> Int { let n = 0; let p = with c = HP(&mut n) { c.peek() }; *p }
