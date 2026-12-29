// corpus.md §5.K.208 R-hand-out-of-state-another-clause-writes ❌ R-HandOut: `peeks` lends the handler's state and `set` may write it, while `p` is live; only the clause is at fault
// Found by breaking the self-hosted check: with a mutant of `shows` (entering.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-HandOut @6
//~ UNCHECKED outcome
effect Rd { tail op peeks() -> &{self} Int; tail op set(v: Int) -> Unit; }
handler S(mut m: &mut Int) for Rd shared { tail peeks() { &*self.m } tail set(v: Int) {} }
fn main() -> Int { let x = 1; let y = 2; let z = 3; let r = with h = S(&mut x) { let p = h.peeks(); h.set(5); 0 }; r }
