// corpus.md §5.S.2 R-state-lend-result-through-fn-box ❌ R-HandOut, R-Loan: R-state-lend-two-clauses-box with the result passed through `fn id(x: &Int) -> &Int`
// `id`'s result holds what its argument borrows, the instance's state (decision 7805).
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation receiver-loan
effect Pk2 { tail op peek() -> &Int; tail op poke() -> Unit; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pk2 { tail peek() { &**self.h } tail poke() { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn id(x: &Int) -> &Int { x }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = with c = HP[al](&mut b) { let p = id(c.peek()); c.poke(); *p }; destroy[al] b; v }
