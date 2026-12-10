// corpus.md §5.S.2 R-state-lend-shared-receiver-escape ❌ R-Escape: R-state-lend-finally-writes-under-result under a `shared` receiver
// A `shared` receiver's results borrow its state too (decision 7805); its uses are shared and meet them, but `finally` writes, and the `with`'s value outlives the instance.
//~ ERROR R-Escape @7
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; tail op poke() -> Unit; }
handler HP(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } tail poke() { } finally { *self.h = 9 } }
fn main() -> Int { let n = 1; let p = with c = HP(&mut n) { c.peek() }; *p }
