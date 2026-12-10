// corpus.md §5.S.2 R-state-lend-declared-empty-box ❌ R-HandOut: an op declared `-> &{} Int` whose clause hands out `&**self.h`, a borrow of the state
// Under decision 7805 `&**self.h` borrows the instance's state, which `&{}` does not admit: R-HandOut at the clause. Before, the borrow held only what the field borrows, which `&{}` admitted, and `c.poke()` freed what `p` read.
//~ ERROR R-HandOut @6
//~ UNCHECKED violation receiver-loan
effect Pd { tail op peek() -> &{} Int; tail op poke() -> Unit; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pd { tail peek() { &**self.h } tail poke() { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = with c = HP[al](&mut b) { let p = c.peek(); c.poke(); *p }; destroy[al] b; v }
