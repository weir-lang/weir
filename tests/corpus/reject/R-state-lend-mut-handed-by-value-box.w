// corpus.md §5.S.2 R-state-lend-mut-handed-by-value-box ❌ R-HandOut: a clause hands the state's `&mut` by value to `fn rb(x: &mut Box[heap] Int) -> &Int`, under an op declared `-> &{} Int`
// Found by the StateKernel hunt (c06; base and master accept it): R-state-lend-mut-read-by-value-box through a callee.
//~ ERROR R-HandOut @7
//~ UNCHECKED violation object-liveness
effect Pd { tail op peek() -> &{} Int; }
fn rb(x: &mut Box[heap] Int) -> &Int { &**x }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pd { tail peek() { rb(self.h) } finally { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let p = with c = HP[al](&mut b) { c.peek() }; let v = *p; destroy[al] b; v }
