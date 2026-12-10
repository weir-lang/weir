// corpus.md §5.S.2 A-state-lend-shared-result-then-shared-use ✅ value 2: a `shared` receiver's result `&**self.h` over `h: &mut Box[heap] Int`, a shared op between, then read
// A shared use meets a shared borrow of the state (decision 7805) without conflict; the clause `look` writes nothing.
//~ OUTCOME value 2
effect Pk2 { tail op peek() -> &Int; tail op look() -> Int; }
handler HP(mut h: &mut Box[heap] Int) for Pk2 shared { tail peek() { &**self.h } tail look() { **self.h } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = with c = HP(&mut b) { let p = c.peek(); let q = c.look(); *p +% q }; destroy[al] b; v }
