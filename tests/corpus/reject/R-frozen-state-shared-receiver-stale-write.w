// corpus.md §5.S.2 R-frozen-state-shared-receiver-stale-write ❌ W-Type, R-HandOut: a `shared` `c` holding `&mut n` lends `p = c.peek()` (`&*self.h`), then `c.set()` writes `*self.h = 5`, then `*p`
// Refused by the type rules (decision 82), not a monitor: `p` is a shared borrow of a `shared` receiver's state, which receiver-loan does not check, and a clause entered since it was taken lets nothing past it be frozen (`Fresh::No`), so the unchecked run reads the 5 (blind spot "shared receiver, shared borrow", decision 7844). Pins it: the mutants keeping such a borrow fresh fired frozen-referent here.
//~ ERROR R-HandOut @7
//~ ERROR W-Type @7
//~ UNCHECKED outcome
effect Pk { tail op peek() -> &Int; tail op set() -> Unit; }
handler HP(mut h: &mut Int) for Pk shared { tail peek() { &*self.h } tail set() { *self.h = 5 } }
fn main() -> Int { let n = 1; with c = HP(&mut n) { let p = c.peek(); c.set(); *p } }
